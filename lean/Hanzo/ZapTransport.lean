/-
  ZAP Binary Framing & Pure-PQ Enforcement (HIP-0120, HIP-1486)

  Machine-checked properties of the Hanzo Zero-Copy Agent Protocol (ZAP):
  - Length-prefixed binary framing: exact roundtrip `decode (encode f) = some (f, [])`
  - Prefix-free unique decodability: `decode (encode f ++ rest) = some (f, rest)`
  - Batch stream framing roundtrip for arbitrary frame lists
  - Monotonic stream-ID multiplexing: client-even / server-odd parity disjointness
    and strictly increasing allocator non-collision
  - Fail-closed Pure-PQ cryptographic suite lattice (`MLKEM1024 + MLDSA65`)
    strictly rejecting plaintext, classical, and hybrid suites unless an
    explicit signed opt-out witness is presented
-/

namespace Hanzo.ZapTransport

/-- A ZAP wire frame carrying a stream identifier, flags byte, and opaque byte payload. -/
structure Frame where
  streamId : Nat
  flags : Nat
  payload : List Nat
  deriving DecidableEq, Repr

/-- Length-prefixed wire encoding: `[payload.length, streamId, flags] ++ payload`. -/
def encodeFrame (f : Frame) : List Nat :=
  f.payload.length :: f.streamId :: f.flags :: f.payload

/-- Prefix-free decoder returning the parsed frame together with unconsumed trailing bytes. -/
def decodeFrame : List Nat → Option (Frame × List Nat)
  | len :: sid :: flg :: tail =>
    if len ≤ tail.length then
      some ({ streamId := sid, flags := flg, payload := tail.take len }, tail.drop len)
    else
      none
  | _ => none

/-- **Theorem (prefix-free unique decodability):** encoding a frame followed by
    arbitrary trailing wire bytes decodes back to the exact frame and exact
    unconsumed remainder. -/
theorem decode_encode_prefix_free (f : Frame) (rest : List Nat) :
    decodeFrame (encodeFrame f ++ rest) = some (f, rest) := by
  unfold encodeFrame decodeFrame
  simp only [List.cons_append, List.length_append]
  have hle : f.payload.length ≤ f.payload.length + rest.length := Nat.le_add_right _ _
  have htake : (f.payload ++ rest).take f.payload.length = f.payload := by
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  have hdrop : (f.payload ++ rest).drop f.payload.length = rest := by
    rw [List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append]
  simp [hle, htake, hdrop]

/-- **Theorem (exact single-frame bijectivity):** `decodeFrame (encodeFrame f) = some (f, [])`. -/
theorem decode_encode_roundtrip (f : Frame) :
    decodeFrame (encodeFrame f) = some (f, []) := by
  have h := decode_encode_prefix_free f []
  simpa using h

/-- **Theorem (injectivity of ZAP framing):** distinct frames never serialize
    to identical byte sequences. -/
theorem encode_injective (f1 f2 : Frame) (h : encodeFrame f1 = encodeFrame f2) :
    f1 = f2 := by
  have h1 := decode_encode_roundtrip f1
  have h2 := decode_encode_roundtrip f2
  rw [h] at h1
  rw [h1] at h2
  cases h2
  rfl

/-- Encode a stream of ZAP frames by concatenation. -/
def encodeStream : List Frame → List Nat
  | [] => []
  | f :: fs => encodeFrame f ++ encodeStream fs

/-- Decode `n` concatenated ZAP frames from a byte stream. -/
def decodeStream : Nat → List Nat → Option (List Frame × List Nat)
  | 0, bytes => some ([], bytes)
  | n + 1, bytes =>
    match decodeFrame bytes with
    | none => none
    | some (f, rest) =>
      match decodeStream n rest with
      | none => none
      | some (fs, rem) => some (f :: fs, rem)

/-- **Theorem (concatenated multi-frame stream roundtrip):** any sequence of
    concatenated ZAP frames decodes uniquely with zero framing ambiguity. -/
theorem decode_encode_stream (fs : List Frame) (tail : List Nat) :
    decodeStream fs.length (encodeStream fs ++ tail) = some (fs, tail) := by
  induction fs with
  | nil => simp [encodeStream, decodeStream]
  | cons f rest ih =>
    simp only [List.length_cons, encodeStream, List.append_assoc, decodeStream]
    rw [decode_encode_prefix_free f (encodeStream rest ++ tail)]
    simp only [ih]

-- ── Stream-ID Multiplexing Disjointness ──────────────────────

/-- Stream initiator role: client uses even IDs (`2*k`), server uses odd IDs (`2*k + 1`). -/
inductive Role where
  | client
  | server
  deriving DecidableEq, Repr

def allocStreamId (r : Role) (seq : Nat) : Nat :=
  match r with
  | .client => 2 * seq
  | .server => 2 * seq + 1

/-- **Theorem (client/server stream-ID disjointness):** no client-allocated
    stream ID can ever collide with any server-allocated stream ID. -/
theorem client_server_stream_disjoint (c s : Nat) :
    allocStreamId .client c ≠ allocStreamId .server s := by
  simp only [allocStreamId]
  omega

/-- **Theorem (monotonic stream-ID allocator):** strictly increasing sequence
    counters produce strictly increasing stream IDs (zero reuse within a role). -/
theorem stream_id_strictly_monotonic (r : Role) (s1 s2 : Nat) (h : s1 < s2) :
    allocStreamId r s1 < allocStreamId r s2 := by
  cases r <;> simp only [allocStreamId] <;> omega

-- ── Fail-Closed Pure-PQ Suite Lattice (HIP-1486) ─────────────

/-- Cryptographic transport suite levels ordered by quantum resistance. -/
inductive CryptoSuite where
  | plaintext             -- Level 0: unencrypted
  | classicalTLS          -- Level 1: X25519 + Ed25519 / ECDSA
  | hybridPQ              -- Level 2: X25519+MLKEM768 hybrid
  | purePQ_MLKEM1024_MLDSA65  -- Level 3: Pure-PQ ML-KEM-1024 + ML-DSA-65
  deriving DecidableEq, Repr

/-- Security level rank in the suite lattice. -/
def CryptoSuite.rank : CryptoSuite → Nat
  | .plaintext => 0
  | .classicalTLS => 1
  | .hybridPQ => 2
  | .purePQ_MLKEM1024_MLDSA65 => 3

/-- Explicit signed downgrade opt-out witness (disabled by default in Pure-PQ mode). -/
structure DowngradeWitness where
  authorizedSuite : CryptoSuite
  signedByAdmin : Bool
  expiryEpoch : Nat
  deriving DecidableEq, Repr

/-- Fail-closed ZAP transport handshake policy under HIP-1486.
    Without an explicit, valid, unexpired downgrade witness matching the exact
    requested suite, ONLY `purePQ_MLKEM1024_MLDSA65` is admitted. -/
def admitSuite (suite : CryptoSuite) (nowEpoch : Nat)
    (optOut : Option DowngradeWitness) : Bool :=
  match suite with
  | .purePQ_MLKEM1024_MLDSA65 => true
  | other =>
    match optOut with
    | none => false
    | some w =>
      w.signedByAdmin &&
      decide (w.authorizedSuite = other) &&
      decide (nowEpoch < w.expiryEpoch)

/-- **Theorem (Pure-PQ always admitted):** `ML-KEM-1024 + ML-DSA-65` is
    unconditionally admitted without requiring any opt-out witness. -/
theorem pure_pq_always_admitted (now : Nat) (optOut : Option DowngradeWitness) :
    admitSuite .purePQ_MLKEM1024_MLDSA65 now optOut = true := rfl

/-- **Theorem (fail-closed rejection without opt-out):** with no opt-out witness,
    plaintext, classical, and hybrid suites are strictly rejected. -/
theorem non_pq_rejected_by_default (suite : CryptoSuite) (now : Nat)
    (h : suite ≠ .purePQ_MLKEM1024_MLDSA65) :
    admitSuite suite now none = false := by
  cases suite with
  | purePQ_MLKEM1024_MLDSA65 => exact absurd rfl h
  | plaintext => rfl
  | classicalTLS => rfl
  | hybridPQ => rfl

/-- **Theorem (strict lattice dominance):** any suite with rank `< 3` requires
    a valid, admin-signed, unexpired downgrade witness to be admitted. -/
theorem sub_pq_requires_valid_witness (suite : CryptoSuite) (now : Nat)
    (optOut : Option DowngradeWitness)
    (hrank : suite.rank < CryptoSuite.purePQ_MLKEM1024_MLDSA65.rank)
    (hadmit : admitSuite suite now optOut = true) :
    ∃ w, optOut = some w ∧ w.signedByAdmin = true ∧
         w.authorizedSuite = suite ∧ now < w.expiryEpoch := by
  cases suite with
  | purePQ_MLKEM1024_MLDSA65 => simp [CryptoSuite.rank] at hrank
  | plaintext | classicalTLS | hybridPQ =>
    cases optOut with
    | none => simp [admitSuite] at hadmit
    | some w =>
      simp only [admitSuite, Bool.and_eq_true] at hadmit
      exact ⟨w, rfl, hadmit.1.1, of_decide_eq_true hadmit.1.2, of_decide_eq_true hadmit.2⟩

/-- **Theorem (expired witness fail-closed):** an expired downgrade witness
    never admits any non-Pure-PQ suite. -/
theorem expired_witness_rejected (suite : CryptoSuite) (now : Nat)
    (w : DowngradeWitness)
    (hnonpq : suite ≠ .purePQ_MLKEM1024_MLDSA65)
    (hexp : now ≥ w.expiryEpoch) :
    admitSuite suite now (some w) = false := by
  have hnot : ¬ (now < w.expiryEpoch) := by omega
  cases suite with
  | purePQ_MLKEM1024_MLDSA65 => exact absurd rfl hnonpq
  | plaintext | classicalTLS | hybridPQ =>
    simp [admitSuite, hnot]

end Hanzo.ZapTransport
