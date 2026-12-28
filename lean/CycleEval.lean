import CycleRec

/-! Executable two-row evaluation of the cycle recurrence. Out-of-range columns
read zero. Binomials are computed by factorial arithmetic, not Pascal recursion. -/
namespace Path103.Cycles
open Equiv Equiv.Perm

def nextRow (m : ℕ) (x y : List ℕ) : List ℕ :=
  0 :: List.ofFn (fun i : Fin (m+2) ↦
    (m+1) * (x.getD i.val 0 + y.getD (i.val+1) 0))

def rows : ℕ → List ℕ × List ℕ
  | 0 => ([1], [0,0])
  | m+1 =>
    let pair := rows m
    (pair.2, nextRow m pair.1 pair.2)

def evalD (m b : ℕ) : ℕ := (rows m).1.getD b 0

def RowOK (m : ℕ) (x : List ℕ) : Prop :=
  x.length = m+1 ∧ ∀ b, x.getD b 0 = d m b

theorem nextRow_ok {m : ℕ} {x y : List ℕ} (hx : RowOK m x) (hy : RowOK (m+1) y) :
    RowOK (m+2) (nextRow m x y) := by
  constructor
  · simp [nextRow]
  intro b
  cases b with
  | zero => exact (d_succ_zero _).symm
  | succ b =>
    rw [nextRow, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_ofFn]
    split
    · simp only [Option.getD_some, hx.2, hy.2, d_rec]
    · exact (d_invalid _ _ (by omega)).symm

theorem rows_ok (m : ℕ) : RowOK m (rows m).1 ∧ RowOK (m+1) (rows m).2 := by
  induction m with
  | zero =>
    constructor
    · refine ⟨rfl, ?_⟩
      intro b
      cases b with
      | zero => exact d_zero_zero.symm
      | succ b => simp [rows, List.getD_eq_getElem?_getD, d_zero_succ]
    · refine ⟨rfl, ?_⟩
      intro b
      rw [d_one]
      match b with
      | 0 | 1 => rfl
      | b+2 => simp [rows, List.getD_eq_getElem?_getD]
  | succ m ih => exact ⟨ih.2, nextRow_ok ih.1 ih.2⟩

theorem evalD_eq (m b : ℕ) : evalD m b = d m b := (rows_ok m).1.2 b

def evalChoose (k a : ℕ) : ℕ :=
  if a ≤ k then k.factorial / (a.factorial * (k-a).factorial) else 0

theorem evalChoose_eq (k a : ℕ) : evalChoose k a = k.choose a := by
  unfold evalChoose
  split
  · rename_i h
    have e := Nat.choose_mul_factorial_mul_factorial h
    rw [mul_assoc] at e
    rw [← e, Nat.mul_div_cancel _ (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))]
  · rename_i h
    exact (Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)).symm

def evalCoeff (k a b : ℕ) : ℤ :=
  (evalChoose k a : ℤ) * (-1 : ℤ) ^ (k-a-b) * evalD (k-a) b

theorem evalCoeff_eq (k a b : ℕ) :
    evalCoeff k a b = (k.choose a : ℤ) * (-1 : ℤ) ^ (k-a-b) * d (k-a) b := by
  rw [evalCoeff, evalChoose_eq, evalD_eq]

theorem evalCoeff_sum (k a b : ℕ) :
    evalCoeff k a b =
      ∑ σ : Perm (Fin k) with Fintype.card {i // σ i = i} = a ∧ count σ = a + b,
        (sign σ : ℤ) := by
  rw [evalCoeff_eq, signed_class]

theorem evalCoeff_abs (k a b : ℕ) :
    (evalCoeff k a b).natAbs = k.choose a * d (k-a) b := by
  simp [evalCoeff_eq, Int.natAbs_mul, Int.natAbs_pow]

theorem evalCoeff_bound (k a b : ℕ) : (evalCoeff k a b).natAbs ≤ k.factorial := by
  rw [evalCoeff_abs, ← Fintype.card_fin k, ← card_class (α := Fin k)]
  exact (Fintype.card_subtype_le _).trans (by simp [Fintype.card_perm])

end Path103.Cycles
#print axioms Path103.Cycles.evalD_eq
#print axioms Path103.Cycles.evalCoeff_sum
#print axioms Path103.Cycles.evalCoeff_bound
