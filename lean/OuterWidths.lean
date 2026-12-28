import Algorithm
import CycleWork

/-! Widths for the actual cached calls, including arbitrary partial sums
and the final quotient of Algorithm.runCell. -/
namespace Path103.Outer
open Geometry Tables Finset
open scoped Classical

abbrev Cell := ℕ × ℕ × ℕ
abbrev Shape := ℕ × ℕ

def width (n : ℕ) := 2*(n+2)^2 + 4

theorem index_size {n k : ℕ} (hk : k ≤ n) : k.size ≤ width n := by
  have h := Nat.size_le.mpr (Nat.lt_two_pow_self (n := k))
  unfold width
  nlinarith

theorem small_size {n k : ℕ} (hk : k ≤ n+1) : k.size*k + 1 ≤ width n := by
  have h := Nat.size_le.mpr (Nat.lt_two_pow_self (n := k))
  have h' := Nat.mul_le_mul (h.trans hk) hk
  unfold width
  nlinarith

theorem output_mem {n : ℕ} {c : Cell} :
    c ∈ outputKeys n ↔ c.1 ≤ n ∧ c.2.1 ≤ n ∧ c.2.2 ≤ c.2.1 := by
  simp only [outputKeys, mem_filter, mem_product, mem_range, square_mem]
  omega

theorem types_le {k : ℕ} {z : Shape} (hz : z ∈ types k) :
    z.1 + 2*z.2 ≤ k := (mem_filter.mp hz).2

variable {V : Type} (t : Expr V)

def value (c : Cell) (z : Shape) : ℕ :=
  (compile t).count z.1 z.2 (leaves t) finalState c.2

def term (c : Cell) (z : Shape) : ℤ :=
  Cycles.evalCoeff c.1 z.1 z.2 * value t c z

def subtotal (c : Cell) (A : Finset Shape) : ℤ :=
  ∑ z ∈ A, term t c z

theorem quotient_eq (c : Cell) :
    (subtotal t c (types c.1) / (c.1.factorial : ℤ)).toNat =
      runCell t c.1 c.2.1 c.2.2 := rfl

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t : Expr V}
  (h : Expr.Legal G t) (all : ∀ x, x ∈ t.vertices)
include h all

omit [DecidableEq V] in
theorem order_eq : leaves t = Fintype.card V :=
  (leaves_eq t).trans (Fintype.card_congr (Expr.equiv h all))

theorem value_eq {c : Cell} (hc : c ∈ outputKeys (leaves t)) (z : Shape) :
    value t c z = forcedCount (fun p : PathSet G ↦ p.val) z.1 z.2 c.2.1 c.2.2 := by
  obtain ⟨_,hu,hs⟩ := output_mem.mp hc
  change (compile t).count z.1 z.2 (leaves t) finalState (c.2.1,c.2.2) = _
  rw [cached_eq t _ _ _ _ hu (hs.trans hu), evalTable, Plan.root_correct]
  symm
  apply root_bridge G (Expr.equiv h all)
  intro A
  simpa only [Function.comp_apply, finalState, decide_eq_true_eq] using Expr.root h all A

theorem value_size {c : Cell} (hc : c ∈ outputKeys (leaves t)) {z : Shape}
    (hz : z ∈ types c.1) : (value t c z).size ≤ width (leaves t) := by
  rw [value_eq h all hc z, Nat.size_le]
  apply lt_of_le_of_lt (forced_bound G _ _ _ _)
  apply Nat.pow_lt_pow_right (by decide)
  rw [← order_eq h all]
  have hm := types_le hz
  have hk := (output_mem.mp hc).1
  have hp := Nat.mul_le_mul_left (leaves t) (show z.1 + z.2 ≤ leaves t by omega)
  unfold width
  nlinarith

theorem subtotal_eq {c : Cell} (hc : c ∈ outputKeys (leaves t)) (A : Finset Shape) :
    subtotal t c A = partialNum G c.1 c.2.1 c.2.2 A := by
  apply sum_congr rfl
  intro z _
  rw [term, value_eq h all hc z, Cycles.evalCoeff_eq]
  rfl

theorem subtotal_size {c : Cell} (hc : c ∈ outputKeys (leaves t)) {A : Finset Shape}
    (ha : A ⊆ types c.1) : (subtotal t c A).natAbs.size ≤ width (leaves t) := by
  rw [subtotal_eq h all hc A]
  have hk := (output_mem.mp hc).1.trans_eq (order_eq h all)
  apply (Nat.size_le.mpr (quadratic_bits G _ _ _ hk ha)).trans
  rw [← order_eq h all]
  unfold width
  nlinarith [Nat.zero_le (leaves t)]

theorem term_size {c : Cell} (hc : c ∈ outputKeys (leaves t)) {z : Shape}
    (hz : z ∈ types c.1) : (term t c z).natAbs.size ≤ width (leaves t) := by
  simpa [subtotal] using subtotal_size h all hc (singleton_subset_iff.mpr hz)

theorem output_size {c : Cell} (hc : c ∈ outputKeys (leaves t)) :
    (runCell t c.1 c.2.1 c.2.2).size ≤ width (leaves t) := by
  rw [← quotient_eq t c]
  apply le_trans _ (subtotal_size h all hc (Subset.refl _))
  apply Nat.size_le_size
  apply le_trans _ (Int.natAbs_ediv_le_natAbs _ (c.1.factorial : ℤ))
  omega

end Path103.Outer
#print axioms Path103.Outer.term_size
#print axioms Path103.Outer.subtotal_size
#print axioms Path103.Outer.output_size
