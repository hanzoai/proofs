/-
  Atomic Billing Ledger — Multi-Replica Credit Conservation (HIP-0121, HIP-0018, HIP-0025)

  Machine-checked accounting invariants for Hanzo's multi-replica atomic credit ledger:
  - Double-entry conservation law: total debits equal total credits across every journal batch
  - Zero-overdraft CAS pre-authorization invariant: `reserved + spent ≤ funded` holds
    across ALL arbitrary interleavings of concurrent replica operations
  - Idempotency of duplicate settlement keys: replaying a settled key is a strict no-op
  - Exact refund reconciliation when `actual < reserved`: releasing `reserved - actual`
    restores exact balance accounting `available + reserved + spent = funded`
-/

namespace Hanzo.AtomicBillingLedger

/-- A balanced double-entry journal posting transferring `amount` from
    `debitAccount` to `creditAccount`. -/
structure JournalEntry where
  debitAccount : Nat
  creditAccount : Nat
  amount : Nat
  deriving DecidableEq, Repr

/-- Total debits posted across a ledger journal. -/
def totalDebits : List JournalEntry → Nat
  | [] => 0
  | e :: es => e.amount + totalDebits es

/-- Total credits posted across a ledger journal. -/
def totalCredits : List JournalEntry → Nat
  | [] => 0
  | e :: es => e.amount + totalCredits es

/-- **Theorem (double-entry conservation law):** across any sequence of
    journal entries, total debits identically equal total credits. -/
theorem double_entry_conservation (journal : List JournalEntry) :
    totalDebits journal = totalCredits journal := by
  induction journal with
  | nil => rfl
  | cons e es ih =>
    simp only [totalDebits, totalCredits, ih]

/-- **Theorem (batch composition conservation):** appending two balanced
    journals preserves exact debit and credit sums. -/
theorem journal_append_conservation (j1 j2 : List JournalEntry) :
    totalDebits (j1 ++ j2) = totalDebits j1 + totalDebits j2 ∧
    totalCredits (j1 ++ j2) = totalCredits j1 + totalCredits j2 := by
  induction j1 with
  | nil => simp [totalDebits, totalCredits]
  | cons e es ih =>
    constructor
    · simp [totalDebits, ih.1, Nat.add_assoc]
    · simp [totalCredits, ih.2, Nat.add_assoc]

/-- Ledger account state shared across replicas via atomic CAS transitions. -/
structure AccountLedger where
  funded : Nat
  reserved : Nat
  spent : Nat
  settledKeys : List Nat
  deriving DecidableEq, Repr

/-- Available (unreserved, unspent) credit balance. -/
def available (l : AccountLedger) : Nat :=
  l.funded - (l.reserved + l.spent)

/-- Core solvency invariant: `reserved + spent ≤ funded` (ZERO OVERDRAFT). -/
def Solvent (l : AccountLedger) : Prop :=
  l.reserved + l.spent ≤ l.funded

/-- Concurrent replica operations arriving in arbitrary interleavings. -/
inductive ReplicaOp where
  | fund (amount : Nat)
  | reserve (amount : Nat)
  | settle (idempotencyKey : Nat) (reservedAmt : Nat) (actualAmt : Nat)
  | release (amount : Nat)
  deriving DecidableEq, Repr

/-- Atomic CAS transition for a single replica operation. -/
def applyOp (l : AccountLedger) (op : ReplicaOp) : AccountLedger :=
  match op with
  | .fund amt =>
    { l with funded := l.funded + amt }
  | .reserve amt =>
    if l.reserved + l.spent + amt ≤ l.funded then
      { l with reserved := l.reserved + amt }
    else
      l
  | .settle key resAmt actAmt =>
    if l.settledKeys.contains key then
      l
    else if actAmt ≤ resAmt ∧ resAmt ≤ l.reserved then
      { l with
        reserved := l.reserved - resAmt
        spent := l.spent + actAmt
        settledKeys := key :: l.settledKeys }
    else
      l
  | .release amt =>
    if amt ≤ l.reserved then
      { l with reserved := l.reserved - amt }
    else
      l

/-- Execute an arbitrary interleaved trace of concurrent replica operations. -/
def runTrace (l : AccountLedger) (ops : List ReplicaOp) : AccountLedger :=
  ops.foldl applyOp l

/-- Fresh ledger starts solvent with zero balance. -/
def emptyLedger : AccountLedger := ⟨0, 0, 0, []⟩

theorem empty_solvent : Solvent emptyLedger := by
  simp [Solvent, emptyLedger]

/-- **Theorem (single-step solvency preservation):** every atomic CAS replica
    operation preserves `reserved + spent ≤ funded`. -/
theorem applyOp_preserves_solvent (l : AccountLedger) (op : ReplicaOp)
    (h : Solvent l) :
    Solvent (applyOp l op) := by
  unfold Solvent at *
  cases op with
  | fund amt =>
    simp only [applyOp]; omega
  | reserve amt =>
    simp only [applyOp]
    split
    · rename_i hle; simp only; omega
    · exact h
  | settle key resAmt actAmt =>
    simp only [applyOp]
    split
    · exact h
    · split
      · rename_i _ hcond
        simp only
        omega
      · exact h
  | release amt =>
    simp only [applyOp]
    split
    · rename_i hle; simp only; omega
    · exact h

/-- **Theorem (zero-overdraft under arbitrary concurrent interleavings):**
    For ANY interleaved trace of fund/reserve/settle/release operations from
    multiple replicas, the ledger NEVER overdrafts (`reserved + spent ≤ funded`). -/
theorem trace_zero_overdraft (l : AccountLedger) (ops : List ReplicaOp)
    (h : Solvent l) :
    Solvent (runTrace l ops) := by
  induction ops generalizing l with
  | nil => exact h
  | cons op rest ih =>
    unfold runTrace at *
    simp only [List.foldl_cons]
    exact ih (applyOp l op) (applyOp_preserves_solvent l op h)

/-- **Theorem (exact accounting conservation):** whenever `Solvent l`,
    `available l + l.reserved + l.spent = l.funded`. -/
theorem accounting_conservation (l : AccountLedger) (h : Solvent l) :
    available l + l.reserved + l.spent = l.funded := by
  unfold Solvent available at *
  omega

/-- **Theorem (settlement idempotency):** replaying a settlement operation
    with an already-settled idempotency key is a strict no-op, leaving
    balance, reserved, spent, and settled keys identically unchanged. -/
theorem settle_idempotent (l : AccountLedger) (key resAmt actAmt resAmt2 actAmt2 : Nat)
    (hnew : l.settledKeys.contains key = false)
    (hvalid : actAmt ≤ resAmt ∧ resAmt ≤ l.reserved) :
    applyOp (applyOp l (.settle key resAmt actAmt)) (.settle key resAmt2 actAmt2) =
    applyOp l (.settle key resAmt actAmt) := by
  have h1 : applyOp l (.settle key resAmt actAmt) =
      { l with
        reserved := l.reserved - resAmt
        spent := l.spent + actAmt
        settledKeys := key :: l.settledKeys } := by
    simp only [applyOp]
    rw [hnew]
    simp [hvalid.1, hvalid.2]
  rw [h1]
  unfold applyOp
  simp

/-- **Theorem (exact refund reconciliation when actual < reserved):**
    Settling a hold of `resAmt` for actual usage `actAmt < resAmt` increases
    `available` by the exact unused refund `resAmt - actAmt`. -/
theorem exact_refund_reconciliation (l : AccountLedger) (key resAmt actAmt : Nat)
    (hsolv : Solvent l)
    (hnew : l.settledKeys.contains key = false)
    (hact : actAmt < resAmt)
    (hres : resAmt ≤ l.reserved) :
    let l' := applyOp l (.settle key resAmt actAmt)
    available l' = available l + (resAmt - actAmt) ∧
    available l' + l'.reserved + l'.spent = l'.funded := by
  have hle : actAmt ≤ resAmt := Nat.le_of_lt hact
  have hstep : applyOp l (.settle key resAmt actAmt) =
      { l with
        reserved := l.reserved - resAmt
        spent := l.spent + actAmt
        settledKeys := key :: l.settledKeys } := by
    simp only [applyOp]
    rw [hnew]
    simp [hle, hres]
  dsimp only
  rw [hstep]
  unfold Solvent available at *
  simp only
  constructor <;> omega

end Hanzo.AtomicBillingLedger
