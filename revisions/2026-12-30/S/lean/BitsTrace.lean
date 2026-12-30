import BitsAccess
/-! Actual cardinalities for the paper's trial range, including unsuccessful
matrix pairs. Each local pass is priced against the rows of its own shape. -/
namespace Path103.Five.BitsTrace
open Geometry Tables Finset BitsStore BitsAccess BitsCost
variable {V : Type} {n a b : ℕ}

theorem order_free {A I : Type} [DecidableEq A] {f : A → I → W n}
    (hf : Function.Injective f) (q : A) (l : List (Pos I n)) (hl : ∀ p, p ∈ l)
    {xs ys : List (A × W n)} (h : xs.Perm ys) :
    sweep f q l xs = sweep f q l ys := by
  rw [sweep_spec hf _ _ hl,sweep_spec hf _ _ hl,scan_spec,scan_spec,h.length_eq]
  have he := (h.map fun r => if r.1 = q then r.2.toNat else 0).sum_eq
  simp only [he]

theorem node_tag (d : Expr V) {i : ℕ} (hi : i < d.nodes) :
    (put (leaves d) i).toNat = i := by
  apply get_put
  have h := Nat.size_le.mpr (Nat.lt_two_pow_self (n := i))
  have ht := nodes_bound d
  unfold Outer.width
  nlinarith

def paperTree (a b n : ℕ) : Expr V → ℕ
  | .leaf _ => (domain a b n).card
  | .node o l r => paperTree a b n l + paperTree a b n r +
    ((domain a b n).card + (paperTrials o a n ×ˢ paperTrials o b n).card +
      (steps o a b n).card)

theorem paper_tree_bound (d : Expr V) (ha : a ≤ n) (hb : b ≤ n) :
    paperTree a b n d ≤ d.nodes * localBox n := by
  have h := domain_bound ha hb
  induction d with
  | leaf i =>
    rw [paperTree,Expr.nodes,one_mul,localBox]
    omega
  | node o l r il ir =>
    rw [paperTree,Expr.nodes,add_mul,add_mul,one_mul]
    exact Nat.add_le_add (Nat.add_le_add il ir)
      (Nat.add_le_add (Nat.add_le_add h (paper_pair o ha hb).1) (step_bound o ha hb))

def pass (K : ℕ) (d : Expr V) (z : ℕ × ℕ) :=
  let n := leaves d
  let m := words (slots z.1 z.2 n d) (bank d).card n
  (paperTree z.1 z.2 n d + rootVisits z.1 z.2 n) * tick K m n

def work (K : ℕ) (d : Expr V) :=
  let n := leaves d
  (∑ z ∈ types n, pass K d z) +
    (finalVisits n + extra n) * tick K (words 0 (bank d).card n) n

theorem tick_mono {s r : ℕ} (K n : ℕ) (h : s ≤ r) : tick K s n ≤ tick K r n :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ h))

theorem work_bound (K : ℕ) (d : Expr V) :
    work K d ≤ mainFee K (padded d (leaves d)) (capacity (leaves d)) (leaves d) := by
  unfold work mainFee padded
  dsimp only
  conv => rhs; rw [add_assoc (_ * _) (_ ^ 5),add_mul,mul_assoc]
  refine Nat.add_le_add (Outer.sum_budget (Outer.shapes_card_le _) ?_) ?_
  · intro z hz
    have h := types_iff.mp hz
    exact Nat.mul_le_mul (Nat.add_le_add (paper_tree_bound d (by omega) (by omega))
      (root_visit_bound (by omega) (by omega))) (tick_mono K _ (slots_fit d h le_rfl))
  · refine Nat.mul_le_mul (Nat.add_le_add (final_bound _) le_rfl) (tick_mono K _ ?_)
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.zero_le _))
      (Nat.mul_le_mul_left _ (bank_bound d))) le_rfl

theorem total [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : Expr V} {B : ℕ} (h : Supplied G d) (hb : Fintype.card V ≤ B) (K : ℕ) :
    front G d B + work K d ≤ timeMax K B :=
  (Nat.add_le_add le_rfl (work_bound K d)).trans (charge h hb K)

end Path103.Five.BitsTrace
