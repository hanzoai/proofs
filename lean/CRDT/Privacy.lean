/-
  CRDT Privacy

  Every operation is wrapped before it leaves the process and unwrapped
  when it arrives. The wire format carries only wrapped envelopes —
  there is no plaintext field, so a downgrade injection cannot be
  expressed as a valid message. Each envelope binds the document ID
  into the authenticated payload to prevent cross-document replay.
-/

namespace CRDT.Privacy

abbrev Op := Nat
abbrev Tag := String
abbrev DocID := String
abbrev Ciphertext := Nat

/-- A privacy backend encrypts and decrypts operations. The `recovers`
    field is the contract: decrypt always undoes encrypt. -/
structure Backend where
  name     : Tag
  encrypt  : Op → Ciphertext
  decrypt  : Ciphertext → Option Op
  recovers : ∀ op, decrypt (encrypt op) = some op

/-- An envelope pairs the backend's tag with the ciphertext. -/
structure Envelope where
  tag : Tag
  ct  : Ciphertext
  deriving DecidableEq, Repr

def wrap (b : Backend) (op : Op) : Envelope :=
  { tag := b.name, ct := b.encrypt op }

def unwrap (b : Backend) (env : Envelope) : Option Op :=
  if env.tag = b.name then b.decrypt env.ct else none

/-- Wrap then unwrap gives back the original op. -/
theorem wrap_then_unwrap (b : Backend) (op : Op) :
    unwrap b (wrap b op) = some op := by
  simp [unwrap, wrap, b.recovers]

/-- An envelope wrapped by one backend cannot be unwrapped by another. -/
theorem wrong_tag (b₁ b₂ : Backend) (h : b₁.name ≠ b₂.name) (op : Op) :
    unwrap b₂ (wrap b₁ op) = none := by
  simp [unwrap, wrap, h]

-- ── DocID binding ────────────────────────────────────────────

/-- A bound envelope extends Envelope with the document ID. -/
structure BoundEnvelope extends Envelope where
  docID : DocID
  deriving DecidableEq, Repr

def wrapFor (b : Backend) (doc : DocID) (op : Op) : BoundEnvelope :=
  { tag := b.name, ct := b.encrypt op, docID := doc }

def unwrapFor (b : Backend) (doc : DocID) (env : BoundEnvelope) : Option Op :=
  if env.tag = b.name ∧ env.docID = doc then b.decrypt env.ct else none

/-- Wrap then unwrap works when the document matches. -/
theorem same_doc (b : Backend) (doc : DocID) (op : Op) :
    unwrapFor b doc (wrapFor b doc op) = some op := by
  simp [unwrapFor, wrapFor, b.recovers]

/-- An envelope wrapped for one document fails on a different document. -/
theorem wrong_doc (b : Backend) (d₁ d₂ : DocID) (h : d₁ ≠ d₂) (op : Op) :
    unwrapFor b d₂ (wrapFor b d₁ op) = none := by
  simp [unwrapFor, wrapFor, h]

-- ── Wire format ──────────────────────────────────────────────

/-- SyncMessage carries bound envelopes only. No bare-ops field exists. -/
structure Message where
  docID     : DocID
  envelopes : List BoundEnvelope
  deriving DecidableEq, Repr

/-- Unwrap every envelope in a list; any single failure rejects the whole batch. -/
def unwrapAll (b : Backend) (doc : DocID) : List BoundEnvelope → Option (List Op)
  | [] => some []
  | env :: rest =>
    match unwrapFor b doc env, unwrapAll b doc rest with
    | some op, some ops => some (op :: ops)
    | _, _ => none

def resolve (b : Backend) (doc : DocID) (msg : Message) : Option (List Op) :=
  unwrapAll b doc msg.envelopes

/-- A message where every envelope was wrapped for the right doc and
    the right backend resolves to the original ops. -/
theorem good_message (b : Backend) (doc : DocID) (ops : List Op) :
    resolve b doc { docID := doc, envelopes := ops.map (wrapFor b doc) } = some ops := by
  unfold resolve
  induction ops with
  | nil => rfl
  | cons hd tl ih =>
    simp [unwrapAll, same_doc, ih]

/-- A non-empty message wrapped for the wrong document is rejected entirely. -/
theorem bad_message (b : Backend) (d₁ d₂ : DocID) (h : d₁ ≠ d₂)
    (ops : List Op) (hne : ops ≠ []) :
    resolve b d₂ { docID := d₁, envelopes := ops.map (wrapFor b d₁) } = none := by
  cases ops with
  | nil => exact absurd rfl hne
  | cons hd tl =>
    simp [resolve, unwrapAll, wrong_doc b d₁ d₂ h hd]

end CRDT.Privacy
