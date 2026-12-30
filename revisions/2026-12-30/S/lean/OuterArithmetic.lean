import OuterWidths

/-! Arithmetic contract. A signed magnitude word holds width n bits plus a sign.
A grade-school add, compare, multiply or divide is charged a quadratic bit budget.
The price is an explicit abstract tariff, not a benchmark of Lean's runtime. -/
namespace Path103.Outer
open Cycles

def word (n : ℕ) := width n + 1
def unitFee (n : ℕ) := 64 * (word n)^2

/-- Comparison and add use a linear scan. The product and long-division loops
scan at most twice the width for each elementary row. -/
def scanFee (x : ℕ) := 4*x+2
def productFee (x : ℕ) := x * (scanFee (2*x) + 2*x)
def divisionFee (x : ℕ) := x * (2*scanFee (2*x) + 2*x + 1)

theorem tariff (n : ℕ) :
    scanFee (word n) ≤ unitFee n ∧ productFee (word n) ≤ unitFee n ∧
      divisionFee (word n) ≤ unitFee n ∧ word n ≤ unitFee n := by
  have h : 1 ≤ word n := Nat.succ_pos _
  unfold unitFee productFee divisionFee scanFee
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

/-- Multiplication counter for the factorial loop. -/
def fact : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | i+1 =>
    let x := fact i
    ((i+1)*x.1, x.2+1)

theorem fact_spec (m : ℕ) : fact m = (m.factorial,m) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [fact, ih, Nat.factorial_succ]

def negPower : ℕ → ℤ × ℕ
  | 0 => (1,0)
  | i+1 =>
    let x := negPower i
    (x.1 * (-1), x.2+1)

theorem negPower_spec (m : ℕ) : negPower m = ((-1 : ℤ)^m,m) := by
  induction m with
  | zero => simp [negPower]
  | succ m ih => simp only [negPower, ih, pow_succ]

/-- Number of elementary charged steps of the coefficient calculation.
The extra twelve cover the comparison, index subtractions, denominator product,
exact division, signs, casts and final two products. -/
def coefficient (k a b : ℕ) : ℤ × ℕ :=
  let f := fact k
  let g := fact a
  let j := fact (k-a)
  let p := negPower (k-a-b)
  let r := measuredD (k-a) b
  let choose := if a ≤ k then f.1 / (g.1*j.1) else 0
  ((choose : ℤ) * p.1 * r.1, f.2+g.2+j.2+p.2+r.2+12)

theorem coefficient_eq (k a b : ℕ) :
    (coefficient k a b).1 = evalCoeff k a b := by
  simp only [coefficient, fact_spec, negPower_spec, (measuredD_spec _ _).1,
    evalCoeff, evalD_eq, evalChoose]

theorem coefficient_steps {n k a b : ℕ} (hk : k ≤ n) (ha : a ≤ k) :
    (coefficient k a b).2 ≤ 4*n + 5*(n+1)^3 + 12 := by
  simp only [coefficient, fact_spec, negPower_spec]
  have h := (measuredD_spec (k-a) b).2.trans
    (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left (show k-a+1 ≤ n+1 by omega) _))
  omega

/-- All factorial intermediates and the two rolling rows, including the
otherwise unused successor row materialized by rows m. -/
theorem row_widths {n m : ℕ} (hm : m ≤ n+1) :
    m.factorial.size ≤ width n ∧
    (∀ x ∈ (rows m).1, x.size ≤ width n) ∧
    (∀ i, (d m i).size ≤ width n) := by
  have h := small_size hm
  exact ⟨(factorial_bits m).trans h, fun _ hx ↦ (row_entry_bits (rows_ok m).1 hx).trans h,
    fun i ↦ (d_bits m i).trans h⟩

theorem coefficient_widths {n k : ℕ} (hk : k ≤ n) {z : Shape} (hz : z ∈ types k) :
    (z.1.factorial * (k-z.1).factorial).size ≤ width n ∧
    (evalChoose k z.1).size ≤ width n ∧
    (coefficient k z.1 z.2).1.natAbs.size ≤ width n ∧
    (∀ m, m ≤ k-z.1+1 → ∀ i, (d m i).size ≤ width n) ∧
    (∀ m, m+2 ≤ k-z.1+1 → ∀ i, (d m i + d (m+1) (i+1)).size ≤ width n) := by
  have ht := types_le hz
  have h := small_size (n := n) (k := k) (by omega)
  rw [coefficient_eq]
  exact ⟨(denominator_bits k _ (by omega)).trans h,
    (evalChoose_bits k _).trans h, (evalCoeff_bits _ _ _).trans h,
    fun m hm i ↦ (d_bits m i).trans (small_size (by omega)),
    fun m hm i ↦ (addend_bits m i).trans (small_size (by omega))⟩

theorem sign_width (i : ℕ) : (negPower i).1.natAbs = 1 := by
  simp [negPower_spec, Int.natAbs_pow]

end Path103.Outer
#print axioms Path103.Outer.coefficient_eq
#print axioms Path103.Outer.coefficient_steps
#print axioms Path103.Outer.coefficient_widths
#print axioms Path103.Outer.tariff
