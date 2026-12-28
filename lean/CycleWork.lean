import CycleEval
import Mathlib.Data.Nat.Size
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-! A concrete work model for evaluating d. Charge one unit per list constructor
inspected by a read (including nil), per output cons, per integer add and per integer
multiply in a row formula. The lookup is implemented here with an explicit counter.
These are operation counts, not machine instructions. Bit bounds are separate. -/
namespace Path103.Cycles

/-- Value and inspected list constructors, with zero for an out-of-range read. -/
def probe : List ℕ → ℕ → ℕ × ℕ
  | [], _ => (0, 1)
  | x :: _, 0 => (x, 1)
  | _ :: xs, i+1 =>
    let r := probe xs i
    (r.1, r.2+1)

theorem probe_spec (x : List ℕ) (i : ℕ) :
    (probe x i).1 = x.getD i 0 ∧ (probe x i).2 = min x.length i + 1 := by
  induction x generalizing i with
  | nil => simp [probe, List.getD_eq_getElem?_getD]
  | cons y x ih =>
    cases i with
    | zero => simp [probe, List.getD_eq_getElem?_getD]
    | succ i =>
      simp only [probe, (ih i).1, (ih i).2, List.getD_eq_getElem?_getD,
        List.getElem?_cons_succ, List.length_cons]
      exact ⟨trivial, by omega⟩

def fillWork (m : ℕ) (x y : List ℕ) : ℕ :=
  1 + ∑ i : Fin (m+2), ((probe x i.val).2 + (probe y (i.val+1)).2 + 3)

def rowWork : ℕ → ℕ
  | 0 => 3
  | m+1 => rowWork m + fillWork m (rows m).1 (rows m).2

def evalWork (m b : ℕ) : ℕ := rowWork m + (probe (rows m).1 b).2

theorem fillWork_le (m : ℕ) (x y : List ℕ) :
    fillWork m x y ≤ 1 + (m+2) * (2*m+8) := by
  unfold fillWork
  apply Nat.add_le_add_left
  have h := Finset.sum_le_card_nsmul Finset.univ
    (fun i : Fin (m+2) ↦ (probe x i.val).2 + (probe y (i.val+1)).2 + 3)
    (2*m+8) (by
      intro i _
      rw [(probe_spec _ _).2, (probe_spec _ _).2]
      omega)
  simpa only [Finset.card_fin, smul_eq_mul] using h

theorem rowWork_le (m : ℕ) : rowWork m ≤ 3*(m+1)^3 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [rowWork]
    have h := fillWork_le m (rows m).1 (rows m).2
    nlinarith

theorem evalWork_le (m b : ℕ) : evalWork m b ≤ 5*(m+1)^3 := by
  rw [evalWork, (probe_spec _ _).2, (rows_ok m).1.1]
  have h := Nat.min_le_left (m+1) b
  nlinarith [rowWork_le m, Nat.zero_le (m^3)]

/-- A binary magnitude bound valid also at 0! and 1!. -/
theorem factorial_bits (n : ℕ) : n.factorial.size ≤ n.size * n + 1 := by
  rw [Nat.size_le, pow_succ, pow_mul]
  have h := (Nat.factorial_le_pow n).trans
    (Nat.pow_le_pow_left (Nat.lt_size_self n).le n)
  have hp : 0 < (2^n.size)^n := Nat.pow_pos (Nat.pow_pos (by decide))
  omega

theorem d_bits (n b : ℕ) : (d n b).size ≤ n.size * n + 1 :=
  (Nat.size_le_size (d_bound n b)).trans (factorial_bits n)

theorem row_entry_bits {m : ℕ} {x : List ℕ} (hx : RowOK m x) {v : ℕ} (hv : v ∈ x) :
    v.size ≤ m.size * m + 1 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hv
  have h := hx.2 i
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h
  rw [h]
  exact d_bits m i

theorem addend_bits (m b : ℕ) :
    (d m b + d (m+1) (b+1)).size ≤ (m+2).size * (m+2) + 1 := by
  have h := Nat.le_mul_of_pos_left (d m b + d (m+1) (b+1)) (Nat.succ_pos m)
  rw [← d_rec] at h
  exact (Nat.size_le_size h).trans (d_bits _ _)

theorem denominator_bits (k a : ℕ) (ha : a ≤ k) :
    (a.factorial * (k-a).factorial).size ≤ k.size * k + 1 := by
  have h := Nat.le_mul_of_pos_left (a.factorial * (k-a).factorial) (Nat.choose_pos ha)
  rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial ha] at h
  exact (Nat.size_le_size h).trans (factorial_bits k)

theorem evalCoeff_bits (k a b : ℕ) :
    (evalCoeff k a b).natAbs.size ≤ k.size * k + 1 :=
  (Nat.size_le_size (evalCoeff_bound k a b)).trans (factorial_bits k)

theorem evalChoose_bits (k a : ℕ) :
    (evalChoose k a).size ≤ k.size * k + 1 := by
  apply le_trans _ (factorial_bits k)
  apply Nat.size_le_size
  unfold evalChoose
  split
  · exact Nat.div_le_self _ _
  · exact Nat.zero_le _

/-- A measured entry returns its value and the cost of the two list reads,
integer addition, integer multiplication and writing the result. -/
def measuredEntry (m : ℕ) (x y : List ℕ) (i : Fin (m+2)) : ℕ × ℕ :=
  let u := probe x i.val
  let v := probe y (i.val+1)
  ((m+1) * (u.1 + v.1), u.2 + v.2 + 3)

def measuredFill (m : ℕ) (x y : List ℕ) : List ℕ × ℕ :=
  let e := List.ofFn (measuredEntry m x y)
  (0 :: e.map Prod.fst, 1 + (e.map Prod.snd).sum)

theorem measuredFill_spec (m : ℕ) (x y : List ℕ) :
    measuredFill m x y = (nextRow m x y, fillWork m x y) := by
  simp only [measuredFill, List.map_ofFn, List.sum_ofFn, Function.comp_def,
    measuredEntry, nextRow, fillWork, (probe_spec _ _).1]

def measuredRows : ℕ → (List ℕ × List ℕ) × ℕ
  | 0 => (([1], [0,0]), 3)
  | m+1 =>
    let pair := measuredRows m
    let t := measuredFill m pair.1.1 pair.1.2
    ((pair.1.2, t.1), pair.2 + t.2)

theorem measuredRows_spec (m : ℕ) : measuredRows m = (rows m, rowWork m) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [measuredRows, ih, measuredFill_spec, rows, rowWork]

def measuredD (m b : ℕ) : ℕ × ℕ :=
  let pair := measuredRows m
  let r := probe pair.1.1 b
  (r.1, pair.2 + r.2)

/-- The measured evaluator returns the mathematical count and a cubic charge bound. -/
theorem measuredD_spec (m b : ℕ) :
    (measuredD m b).1 = d m b ∧ (measuredD m b).2 ≤ 5*(m+1)^3 := by
  simp only [measuredD, measuredRows_spec]
  exact ⟨(probe_spec _ _).1.trans (evalD_eq _ _), evalWork_le _ _⟩

end Path103.Cycles
#print axioms Path103.Cycles.measuredD_spec
#print axioms Path103.Cycles.row_entry_bits
#print axioms Path103.Cycles.addend_bits
#print axioms Path103.Cycles.denominator_bits
#print axioms Path103.Cycles.evalChoose_bits
#print axioms Path103.Cycles.evalCoeff_bits
