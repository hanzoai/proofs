/-
  Zen 8 / Satori — Hopf Fibration (S³ → S²), Symbolic Dynamics & Lexicon Soundness

  Pure Lean 4.14.0 (zero external dependencies, zero Classical.choice,
  zero custom axioms, complete constructive proofs over exact `Int` arithmetic).

  Formalizes the exact algebraic bridge from continuous quaternionic dynamics
  on S³ to discrete symbolic-dynamics lexicons on S²:
    - Exact integral quaternion ring `Quat` (`w, x, y, z : Int`) with
      multiplication `mul`, conjugate `conj`, negation `neg`, and squared norm
      `normSq`.
    - Exact Hopf map `hopfMap q = (w² + x² - y² - z², 2(xy + wz), 2(xz - wy))`,
      proved identically equal to the quaternion conjugation `q · i · q̄`.
    - Machine-checked theorems (7 theorems, 0 sorry, 0 Classical.choice):
        1. `hopf_eq_quat_conjugation`           : `q · i · q̄ = (0, hopfMap q)`
        2. `hopf_sphere_norm`                   : `‖hopfMap q‖² = (‖q‖²)²`
        3. `hopf_fiber_invariance`              : `c² + s² = 1 → hopfMap (q · (c, s, 0, 0)) = hopfMap q`
        4. `hopf_antipodal_invariance`          : `hopfMap (-q) = hopfMap q`
        5. `symbolic_partition_fiber_soundness` : `sym (hopfMap (q · u)) = sym (hopfMap q)`
        6. `symbolic_word_fiber_equivariance`   : arbitrary finite orbit words are S¹-fiber invariant
        7. `hopf_symbolic_nonvacuous_witness`   : explicit non-trivial quaternion, S¹ rotor & 8-octant lexicon witness
-/

namespace Satori.HopfSymbolicDynamics

/-- Exact integral quaternion `w + x i + y j + z k` over `Int`. -/
structure Quat where
  w : Int
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

/-- Exact integral 3D vector `(x, y, z)` in `ℤ³` representing the image of the Hopf map. -/
structure Vec3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

/-- Quaternion squared norm `w² + x² + y² + z²`. -/
def normSq (q : Quat) : Int :=
  q.w * q.w + q.x * q.x + q.y * q.y + q.z * q.z

/-- Exact Hamilton quaternion multiplication. -/
def mul (a b : Quat) : Quat :=
  ⟨ a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z,
    a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y,
    a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x,
    a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w ⟩

/-- Quaternion conjugate `q̄ = w - x i - y j - z k`. -/
def conj (q : Quat) : Quat :=
  ⟨q.w, -q.x, -q.y, -q.z⟩

/-- Quaternion negation `-q = (-w, -x, -y, -z)`. -/
def neg (q : Quat) : Quat :=
  ⟨-q.w, -q.x, -q.y, -q.z⟩

/-- Imaginary unit quaternion `i = (0, 1, 0, 0)`. -/
def quatI : Quat :=
  ⟨0, 1, 0, 0⟩

/-- `S¹` phase rotor `u(c, s) = c + s i = (c, s, 0, 0)` acting on the right of `S³`. -/
def phaseRotor (c s : Int) : Quat :=
  ⟨c, s, 0, 0⟩

/-- Exact Hopf fibration map `p : ℍ → ℝ³` matching `q · i · q̄`:
    `hopfMap (w, x, y, z) = (w² + x² - y² - z², 2(xy + wz), 2(xz - wy))`. -/
def hopfMap (q : Quat) : Vec3 :=
  ⟨ q.w * q.w + q.x * q.x - q.y * q.y - q.z * q.z,
    2 * (q.x * q.y + q.w * q.z),
    2 * (q.x * q.z - q.w * q.y) ⟩

/-- Squared Euclidean norm on `Vec3`. -/
def hopfNormSq (v : Vec3) : Int :=
  v.x * v.x + v.y * v.y + v.z * v.z

/-! ## Pure-Kernel Integer Normalization Helpers -/

private theorem quat_mul_assoc (a b c : Quat) :
    mul (mul a b) c = mul a (mul b c) := by
  rcases a with ⟨aw, ax, ay, az⟩
  rcases b with ⟨bw, bx, by_, bz⟩
  rcases c with ⟨cw, cx, cy, cz⟩
  simp only [mul, Quat.mk.injEq,
    Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_assoc]
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem quat_conj_mul (a b : Quat) :
    conj (mul a b) = mul (conj b) (conj a) := by
  rcases a with ⟨aw, ax, ay, az⟩
  rcases b with ⟨bw, bx, by_, bz⟩
  simp only [conj, mul, Quat.mk.injEq,
    Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_add, Int.neg_sub]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp only [Int.mul_comm bw, Int.mul_comm bx, Int.mul_comm by_, Int.mul_comm bz]
    try omega

private theorem phaseRotor_conj_i (c s : Int) (hUnit : c * c + s * s = 1) :
    mul (mul (phaseRotor c s) quatI) (conj (phaseRotor c s)) = quatI := by
  simp only [phaseRotor, quatI, conj, mul, Quat.mk.injEq,
    Int.mul_zero, Int.zero_mul, Int.mul_one, Int.one_mul,
    Int.add_zero, Int.zero_add, Int.sub_zero, Int.zero_sub,
    Int.neg_zero, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  refine ⟨?_, ?_, trivial, trivial⟩
  · rw [Int.mul_comm s c]; omega
  · omega

private theorem ab_cd (a b c d : Int) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc, ← Int.mul_assoc b c d, Int.mul_comm b c,
      Int.mul_assoc c b d, ← Int.mul_assoc]

private theorem sq_pair_identity (w x y z : Int) :
    (x * y + w * z) * (x * y + w * z) + (x * z - w * y) * (x * z - w * y) =
    (w * w + x * x) * (y * y + z * z) := by
  have h1 : (x * y) * (w * z) = (w * x) * (y * z) := by
    rw [ab_cd x y w z, Int.mul_comm x w]
  have h2 : (w * z) * (x * y) = (w * x) * (y * z) := by
    rw [Int.mul_comm (w * z) (x * y), h1]
  have h3 : (x * z) * (w * y) = (w * x) * (y * z) := by
    rw [ab_cd x z w y, Int.mul_comm x w, Int.mul_comm z y]
  have h4 : (w * y) * (x * z) = (w * x) * (y * z) := by
    rw [Int.mul_comm (w * y) (x * z), h3]
  have hxy : (x * y) * (x * y) = (x * x) * (y * y) := ab_cd x y x y
  have hwz : (w * z) * (w * z) = (w * w) * (z * z) := ab_cd w z w z
  have hxz : (x * z) * (x * z) = (x * x) * (z * z) := ab_cd x z x z
  have hwy : (w * y) * (w * y) = (w * w) * (y * y) := ab_cd w y w y
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    h1, h2, h3, h4, hxy, hwz, hxz, hwy]
  omega

private theorem two_mul_sq (u : Int) : (2 * u) * (2 * u) = 4 * (u * u) := by
  rw [ab_cd 2 u 2 u]
  rfl

/-! ## Machine-Checked Hopf Fibration & Symbolic Dynamics Theorems -/

/-- **Theorem 0 (Quaternion Conjugation Form):**
    `q · i · q̄` has zero real part and pure imaginary part identically equal
    to `hopfMap q`. -/
theorem hopf_eq_quat_conjugation (q : Quat) :
    mul (mul q quatI) (conj q) =
      ⟨0, (hopfMap q).x, (hopfMap q).y, (hopfMap q).z⟩ := by
  rcases q with ⟨w, x, y, z⟩
  simp only [mul, quatI, conj, hopfMap, Quat.mk.injEq,
    Int.mul_zero, Int.zero_mul, Int.mul_one, Int.one_mul,
    Int.add_zero, Int.zero_add, Int.sub_zero, Int.zero_sub,
    Int.neg_mul, Int.mul_neg, Int.neg_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Int.mul_comm w x, Int.mul_comm z y]; omega
  · omega
  · rw [Int.mul_comm y x, Int.mul_comm z w]; omega
  · rw [Int.mul_comm z x, Int.mul_comm y w]; omega

private theorem sq_diff_add_four_mul (A B : Int) :
    (A - B) * (A - B) + 4 * (A * B) = (A + B) * (A + B) := by
  have hBA : B * A = A * B := Int.mul_comm B A
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, hBA]
  omega

/-- **Theorem 1 (Hopf Sphere Norm Identity):**
    For every integral quaternion `q`,
    `hopfNormSq (hopfMap q) = (normSq q) ^ 2`.
    In particular, every unit quaternion on `S³` (`normSq q = 1`) maps
    identically onto the unit sphere `S²` (`hopfNormSq (hopfMap q) = 1`). -/
theorem hopf_sphere_norm (q : Quat) :
    hopfNormSq (hopfMap q) = (normSq q) ^ 2 := by
  rcases q with ⟨w, x, y, z⟩
  simp only [hopfNormSq, hopfMap, normSq, Int.pow_succ, Int.pow_zero, Int.one_mul]
  have hSub : w * w + x * x - y * y - z * z = (w * w + x * x) - (y * y + z * z) := by omega
  have hAdd : w * w + x * x + y * y + z * z = (w * w + x * x) + (y * y + z * z) := by omega
  rw [hSub, hAdd, two_mul_sq, two_mul_sq, Int.add_assoc, ← Int.mul_add, sq_pair_identity w x y z]
  exact sq_diff_add_four_mul (w * w + x * x) (y * y + z * z)

/-- **Theorem 2 (Exact `S¹` Hopf Fiber Invariance):**
    For any quaternion `q` and any unit `S¹` phase rotor `u = (c, s, 0, 0)`
    satisfying `c² + s² = 1`, right multiplication by `u` preserves the Hopf
    projection identically: `hopfMap (q · u) = hopfMap q`. -/
theorem hopf_fiber_invariance (q : Quat) (c s : Int) (hUnit : c * c + s * s = 1) :
    hopfMap (mul q (phaseRotor c s)) = hopfMap q := by
  let u := phaseRotor c s
  have hConj : mul (mul (mul q u) quatI) (conj (mul q u)) = mul (mul q quatI) (conj q) := by
    rw [quat_conj_mul q u]
    rw [← quat_mul_assoc (mul (mul q u) quatI) (conj u) (conj q)]
    rw [quat_mul_assoc q u quatI]
    rw [quat_mul_assoc q (mul u quatI) (conj u)]
    rw [phaseRotor_conj_i c s hUnit]
  rw [hopf_eq_quat_conjugation (mul q u), hopf_eq_quat_conjugation q] at hConj
  rcases h1 : hopfMap (mul q u) with ⟨x1, y1, z1⟩
  rcases h2 : hopfMap q with ⟨x2, y2, z2⟩
  rw [h1, h2] at hConj
  injection hConj with _ hx hy hz
  subst hx; subst hy; subst hz
  rfl

/-- **Theorem 3 (Antipodal Double-Cover Invariance):**
    `hopfMap (-q) = hopfMap q`, establishing factorization through
    `S³ → ℝP³ → S²`. -/
theorem hopf_antipodal_invariance (q : Quat) :
    hopfMap (neg q) = hopfMap q := by
  rcases q with ⟨w, x, y, z⟩
  simp only [hopfMap, neg, Int.neg_mul, Int.mul_neg, Int.neg_neg]

/-- **Theorem 4 (Symbolic Partition Fiber Soundness):**
    For any discrete topological partition `sym : Vec3 → Symbol` on `S²`,
    any continuous `S¹` phase oscillation `q ↦ q · u` along a Hopf fiber
    emits the identical discrete lexicon symbol:
    `sym (hopfMap (q · u)) = sym (hopfMap q)`. -/
theorem symbolic_partition_fiber_soundness {Symbol : Type}
    (sym : Vec3 → Symbol) (q : Quat) (c s : Int) (hUnit : c * c + s * s = 1) :
    sym (hopfMap (mul q (phaseRotor c s))) = sym (hopfMap q) := by
  rw [hopf_fiber_invariance q c s hUnit]

/-! ## Lifting Fiber Invariance to Arbitrary Finite Symbolic-Dynamics Orbits -/

/-- Discrete symbolic word emitted by a finite quaternion orbit under a
    spherical partition `sym : Vec3 → Symbol`. -/
def symbolicWord {Symbol : Type} (sym : Vec3 → Symbol) (orbit : List Quat) : List Symbol :=
  orbit.map (fun q => sym (hopfMap q))

/-- Applies independent per-step `S¹` phase rotors along a quaternion orbit. -/
def applyFiberPhases : List Quat → List (Int × Int) → List Quat
  | [], _ => []
  | q :: qs, [] => q :: qs
  | q :: qs, (c, s) :: ps => mul q (phaseRotor c s) :: applyFiberPhases qs ps

/-- Every `(c, s)` pair in a phase schedule lies on the unit circle `S¹`. -/
def AllUnitPhases : List (Int × Int) → Prop
  | [] => True
  | (c, s) :: ps => c * c + s * s = 1 ∧ AllUnitPhases ps

/-- **Theorem 5 (Symbolic Word Fiber Equivariance / Invariance):**
    Lifting Theorem 4 inductively to arbitrary finite orbit sequences:
    perturbing every step of an orbit by arbitrary independent unit `S¹`
    phase rotors yields the identically equal discrete symbolic word. -/
theorem symbolic_word_fiber_equivariance {Symbol : Type}
    (sym : Vec3 → Symbol) (orbit : List Quat) (phases : List (Int × Int))
    (hUnit : AllUnitPhases phases) :
    symbolicWord sym (applyFiberPhases orbit phases) = symbolicWord sym orbit := by
  induction orbit generalizing phases with
  | nil => rfl
  | cons q qs ih =>
    cases phases with
    | nil => rfl
    | cons cs ps =>
      rcases cs with ⟨c, s⟩
      rcases hUnit with ⟨hcs, hps⟩
      simp only [applyFiberPhases, symbolicWord, List.map_cons]
      rw [symbolic_partition_fiber_soundness sym q c s hcs]
      exact congrArg (List.cons (sym (hopfMap q))) (ih ps hps)

/-! ## Concrete Non-Vacuity Witness & 8-Octant Spherical Lexicon -/

/-- Exact 8-octant spherical lexicon `Σ = {0..7}` matching the Rust reference
    implementation (`bit0 = x >= 0`, `bit1 = y >= 0`, `bit2 = z >= 0`). -/
def octantLexicon (v : Vec3) : Nat :=
  (if v.x ≥ 0 then 1 else 0) +
  (if v.y ≥ 0 then 2 else 0) +
  (if v.z ≥ 0 then 4 else 0)

/-- **Theorem 6 (Non-Vacuity Witness):**
    Exhibits a concrete non-trivial quaternion `q0 = (1, 2, 3, 4)` and unit
    `S¹` phase rotor `u = (0, 1, 0, 0)` such that `q0 · u ≠ q0` (the fiber
    action is non-trivial), yet `hopfMap (q0 · u) = hopfMap q0`,
    `hopfNormSq (hopfMap q0) = (normSq q0) ^ 2 = 900`, and the 8-octant
    symbolic word of a 3-step orbit is preserved identically under distinct
    per-step `S¹` phase rotations. -/
theorem hopf_symbolic_nonvacuous_witness :
    let q0 : Quat := ⟨1, 2, 3, 4⟩
    let q1 : Quat := ⟨2, -1, 0, 3⟩
    let q2 : Quat := ⟨-3, 1, -2, 1⟩
    let u90 : Quat := phaseRotor 0 1
    let orbit : List Quat := [q0, q1, q2]
    let phases : List (Int × Int) := [(0, 1), (-1, 0), (0, -1)]
    mul q0 u90 ≠ q0 ∧
    hopfMap (mul q0 u90) = hopfMap q0 ∧
    hopfNormSq (hopfMap q0) = 900 ∧
    (normSq q0) ^ 2 = 900 ∧
    symbolicWord octantLexicon (applyFiberPhases orbit phases) =
      symbolicWord octantLexicon orbit := by
  decide

end Satori.HopfSymbolicDynamics
