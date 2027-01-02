/-
  Witness capacity on the reachable domain.  All cardinal bounds count code
  words.  They do not charge the program, a shared codebook, or its lookup.
  The distance specialization uses integer units of a fixed resolution.
-/
namespace Satori.WitnessCapacity

universe u v w

/-! ## Choosing an acceptable reconstruction by finite search -/

/-- Construct a code index without a choice principle. -/
def selectCode : (n : Nat) → (p : Fin n → Prop) →
    (∀ i, Decidable (p i)) → (∃ i, p i) → {i // p i}
  | 0, _, _, h => False.elim (by obtain ⟨i, _⟩ := h; exact Fin.elim0 i)
  | n + 1, p, dec, h =>
    match dec 0 with
    | .isTrue h0 => ⟨0, h0⟩
    | .isFalse h0 =>
      let r := selectCode n (fun i => p i.succ) (fun i => dec i.succ)
        ((Fin.exists_fin_succ.mp h).resolve_left h0)
      ⟨r.val.succ, r.property⟩

/-- A code can choose one of k possible outputs for each projected value. -/
def Realizable {A : Type u} {G : Type v} {M : Type w}
    (project : A → G) (ok : A → M → Prop) (k : Nat) : Prop :=
  ∃ (encode : A → Fin k) (decode : G → Fin k → M),
    ∀ a, ok a (decode (project a) (encode a))

/-- One shared table, with k centers per projection. Centers may repeat.
    Each reachable record must be covered by some center of its own fiber. -/
def Covered {A : Type u} {G : Type v} {M : Type w}
    (project : A → G) (ok : A → M → Prop) (k : Nat) : Prop :=
  ∃ centers : G → Fin k → M, ∀ a, ∃ i, ok a (centers (project a) i)

/-- Necessary and sufficient covering condition, for any decidable distortion
    predicate. A single table is supplied for all fibers, including empty ones. -/
theorem realizable_iff_covered {A : Type u} {G : Type v} {M : Type w}
    (project : A → G) (ok : A → M → Prop) (dec : ∀ a m, Decidable (ok a m))
    (k : Nat) : Realizable project ok k ↔ Covered project ok k := by
  constructor
  · rintro ⟨encode, decode, h⟩
    exact ⟨decode, fun a => ⟨encode a, h a⟩⟩
  · rintro ⟨centers, h⟩
    let select := fun a => selectCode k (fun i => ok a (centers (project a) i))
      (fun i => dec a (centers (project a) i)) (h a)
    exact ⟨fun a => (select a).val, centers, fun a => (select a).property⟩

/-- Worst-case radius ε on individual records, not average distortion. -/
theorem approximate_bits_iff_cover {A : Type u} {G : Type v} {M : Type w}
    (project : A → G) (meaning : A → M) (d : M → M → Nat) (ε b : Nat) :
    Realizable project (fun a m => d (meaning a) m ≤ ε) (2 ^ b) ↔
    Covered project (fun a m => d (meaning a) m ≤ ε) (2 ^ b) :=
  realizable_iff_covered project _ (fun _ _ => inferInstance) _

/-! ## A constructive cardinality bound for separated points -/

/-- Delete one unused code and close the gap in the numbering. -/
def skipCode {n : Nat} (a x : Fin (n + 1)) (h : x ≠ a) : Fin n :=
  ⟨if x.val < a.val then x.val else x.val - 1, by
    have hne : x.val ≠ a.val := fun he => h (Fin.ext he)
    split <;> omega⟩

theorem skipCode_injective {n : Nat} {a x y : Fin (n + 1)}
    (hx : x ≠ a) (hy : y ≠ a) (eq : skipCode a x hx = skipCode a y hy) : x = y := by
  have h := congrArg Fin.val eq
  have hxa : x.val ≠ a.val := fun he => hx (Fin.ext he)
  have hya : y.val ≠ a.val := fun he => hy (Fin.ext he)
  simp only [skipCode] at h
  apply Fin.ext
  split at h <;> split at h <;> omega

theorem injection_bound {m n : Nat} (f : Fin m → Fin n)
    (hinj : ∀ i j, f i = f j → i = j) : m ≤ n := by
  induction m generalizing n with
  | zero => exact Nat.zero_le n
  | succ m ih =>
    cases n with
    | zero => exact Fin.elim0 (f 0)
    | succ n =>
      have hne (i : Fin m) : f i.castSucc ≠ f (Fin.last m) := by
        intro h
        have hx := congrArg Fin.val (hinj _ _ h)
        change i.val = m at hx
        omega
      apply Nat.succ_le_succ
      apply ih (fun i => skipCode (f (Fin.last m)) (f i.castSucc) (hne i))
      intro i j he
      exact Fin.castSucc_inj.mp (hinj _ _ (skipCode_injective (hne i) (hne j) he))

/-- Any set of records in one fiber, no two of which could share an acceptable
    output, forces at least as many distinct codes as there are records. -/
theorem separated_fiber_bound {A : Type u} {G : Type v} {M : Type w}
    {project : A → G} {ok : A → M → Prop} {k n : Nat}
    (code : Realizable project ok k) (g : G) (point : Fin n → A)
    (fiber : ∀ i, project (point i) = g)
    (sep : ∀ i j m, ok (point i) m → ok (point j) m → i = j) : n ≤ k := by
  obtain ⟨encode, decode, h⟩ := code
  apply injection_bound (fun i => encode (point i))
  intro i j he
  have hi := h (point i)
  have hj := h (point j)
  rw [fiber i, he] at hi
  rw [fiber j] at hj
  exact sep i j _ hi hj

/-- A strict 2ε packing gives a necessary bound. Equality at 2ε is
    insufficient, since two records could share their midpoint. -/
theorem approximate_packing_bound {A : Type u} {G : Type v} {M : Type w}
    (project : A → G) (meaning : A → M) (d : M → M → Nat)
    (triangle : ∀ x y z, d x y ≤ d x z + d y z)
    (ε b n : Nat) (code : Realizable project (fun a m => d (meaning a) m ≤ ε) (2 ^ b))
    (g : G) (point : Fin n → A) (fiber : ∀ i, project (point i) = g)
    (packing : ∀ i j, i ≠ j → 2 * ε < d (meaning (point i)) (meaning (point j))) :
    n ≤ 2 ^ b := by
  apply separated_fiber_bound code g point fiber
  intro i j m hi hj
  by_cases he : i = j
  · exact he
  · have hfar := packing i j he
    have htri := triangle (meaning (point i)) (meaning (point j)) m
    change d (meaning (point i)) m ≤ ε at hi
    change d (meaning (point j)) m ≤ ε at hj
    omega

/-! ## Exact preservation of meaning under migration -/

/-- Enumerate *distinct meanings* using one representative per meaning in
    each fiber. The original records need not have distinct meanings. -/
structure FiberEnumeration {A : Type u} {G : Type v} {M : Type w}
    (project : A → G) (meaning : A → M) where
  count : G → Nat
  point : (g : G) → Fin (count g) → A
  fiber : ∀ g i, project (point g i) = g
  distinct : ∀ g i j, meaning (point g i) = meaning (point g j) → i = j
  index : (a : A) → Fin (count (project a))
  represents : ∀ a, meaning (point (project a) (index a)) = meaning a

/-- Sharp fixed-width criterion. A fallback output makes decoding total
    even on unused codes. Set meaning = id for exact record reconstruction. -/
theorem exact_bits_iff_fiber_bound {A : Type u} {G : Type v} {M : Type w}
    (project : A → G) (meaning : A → M) (fallback : M)
    (enumeration : FiberEnumeration project meaning) (b : Nat) :
    Realizable project (fun a m => m = meaning a) (2 ^ b) ↔
    ∀ g, enumeration.count g ≤ 2 ^ b := by
  constructor
  · intro code g
    apply separated_fiber_bound code g (enumeration.point g) (enumeration.fiber g)
    intro i j m hi hj
    exact enumeration.distinct g i j (Eq.trans (Eq.symm hi) hj)
  · intro h
    let encode : A → Fin (2 ^ b) := fun a =>
      ⟨(enumeration.index a).val, Nat.lt_of_lt_of_le (enumeration.index a).isLt (h _)⟩
    let decode : G → Fin (2 ^ b) → M := fun g i =>
      if hi : i.val < enumeration.count g then meaning (enumeration.point g ⟨i.val, hi⟩)
      else fallback
    refine ⟨encode, decode, ?_⟩
    intro a
    have hi : (encode a).val < enumeration.count (project a) := (enumeration.index a).isLt
    dsimp only [decode]
    rw [dif_pos hi]
    exact enumeration.represents a

/-- If distinct meanings collide, some old meaning must be lost by any
    decoder that has no auxiliary channel. -/
theorem semantic_collision_obstruction {A : Type u} {G : Type v} {M : Type w}
    (project : A → G) (meaning : A → M) (a a' : A)
    (collision : project a = project a') (different : meaning a ≠ meaning a') :
    ¬ ∃ decode : G → M, ∀ x, decode (project x) = meaning x := by
  rintro ⟨decode, h⟩
  exact different ((h a).symm.trans ((congrArg decode collision).trans (h a')))

/-- Loss of an irrelevant tag is a non-injective, meaning-preserving migration. -/
theorem loss_of_tag_preserves_meaning :
    (∃ x y : Bool × Bool, x ≠ y ∧ x.1 = y.1) ∧
    (∃ decode : Bool → Bool, ∀ x : Bool × Bool, decode x.1 = x.1) := by
  exact ⟨⟨(false, true), (false, false), by decide, rfl⟩, ⟨id, fun _ => rfl⟩⟩

end Satori.WitnessCapacity
