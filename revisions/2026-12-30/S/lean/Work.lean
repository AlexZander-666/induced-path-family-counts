import Algorithm
import Input
import TableCost
import TableArithmetic

/-! Aggregate the actual cache scans for the expression across every required
output index and each permissible block shape, without amortizing repeated calls. -/
namespace Path103.Work
open Geometry Tables Finset
variable {V : Type} (t : Expr V)

def across (n : ℕ) (f : (ℕ × ℕ) → ℕ) :=
  ∑ c ∈ outputKeys n, ∑ z ∈ types c.1, f z

theorem output_count (n : ℕ) : (outputKeys n).card ≤ (n+1)^3 := by
  apply (card_filter_le _ _).trans
  simp only [card_product, card_range, square]
  rw [pow_succ, sq, mul_comm]

theorem shape_count {k n : ℕ} (hk : k ≤ n) : (types k).card ≤ (n+1)^2 := by
  apply (card_filter_le _ _).trans
  simp only [card_product, card_range, sq]
  exact Nat.mul_le_mul (Nat.succ_le_succ hk) (Nat.succ_le_succ hk)

theorem across_bound {n : ℕ} (f : (ℕ × ℕ) → ℕ) (B : ℕ)
    (h : ∀ a b, a + 2*b ≤ n → f (a,b) ≤ B) : across n f ≤ (n+1)^5 * B := by
  have aux {α : Type} (s : Finset α) (f : α → ℕ) (d c : ℕ)
      (hs : s.card ≤ d) (hf : ∀ i ∈ s, f i ≤ c) : ∑ i ∈ s, f i ≤ d*c := by
    apply (sum_le_card_nsmul s f c hf).trans
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ hs
  rw [show 5 = 3+2 from rfl, pow_add, mul_assoc]
  apply aux _ _ _ _ (output_count n)
  intro c hc
  have hk := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp (mem_filter.mp hc).1).1)
  apply aux _ _ _ _ (shape_count hk)
  exact fun z hz ↦ h _ _ (Nat.le_trans (mem_filter.mp hz).2 hk)

def readRows (z : ℕ × ℕ) :=
  (compile t).scans z.1 z.2 (leaves t) +
  (compile t).rootScans z.1 z.2 (leaves t) finalState

def readCap (n : ℕ) :=
  n * mergeCap 6 n + (n+1)^6 * ((n+1)^6 * keyCap 6 n)

theorem readRows_le (a b : ℕ) (h : a + 2*b ≤ leaves t) :
    readRows t (a,b) ≤ readCap (leaves t) := by
  have bound := t.plan.lookup_scans finalState (n := leaves t)
    (show a ≤ leaves t by omega) (show b ≤ leaves t by omega)
  rw [states_card, ← leaves_eq] at bound
  rw [readRows, compile_eq]
  exact bound.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _)

theorem reads : across (leaves t) (readRows t) ≤ (leaves t + 1)^5 * readCap (leaves t) :=
  across_bound _ _ (readRows_le t)

theorem readCap_formula (n : ℕ) :
    readCap n = 2*n*(n+1)^104 + (n+1)^26 := by
  unfold readCap mergeCap matrixCap keyCap
  dsimp
  ring

end Path103.Work
#print axioms Path103.Work.reads
#print axioms Path103.Work.readCap_formula
