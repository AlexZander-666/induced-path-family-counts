import Decomposition
/-! Loop domains of the mathematical indexed algorithm. These measure
candidate and successful visits, not reduction of Finset operations. -/
namespace Path103.Five
open Geometry State Finset Tables
variable {a b n : ℕ} {o : Op} {V : Type} {M : Mat} {p q : Hist} {t : Grade}

theorem part_unique (a : ℕ) : Function.Injective (restore a) := by
  have inv (w : ↥inner → ℕ) : part (restore a w) = w := by
    funext i
    simp only [part,restore,fill,if_neg (mem_erase.mp i.property).1,dif_pos i.property]
  exact Function.LeftInverse.injective inv

def passed (o : Op) (a : ℕ) := (trials o a).filter (valid o)
abbrev Step (o : Op) := Trial o × Trial o × (Grade × Grade)
def steps (o : Op) (a b n : ℕ) := passed o a ×ˢ (passed o b ×ˢ grades n)
def increment (o : Op) (L R : GridTable State) (z : Step o) : GridTable State :=
  let M := make o z.1
  let H := make o z.2.1
  push o M H z.2.2 (child L R M H z.2.2)

theorem stream (o : Op) (a b n : ℕ) (L R : GridTable State) :
    (∑ z ∈ steps o a b n, increment o L R z) = forward o a b n L R := by
  have inj (c : ℕ) : Set.InjOn (make o) ↑((trials o c).filter (valid o)) :=
    fun _ hx _ hy => no_duplicates (mem_filter.mp hx).2 (mem_filter.mp hy).2
  rw [steps,sum_product,forward,mats,mats,sum_image (inj a)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_product,sum_image (inj b)]
  rfl

theorem forward_value (o : Op) (l r : Expr V) (hp : p ∈ hs a) (hq : q ∈ hs b)
    (ht : t ∈ square n) :
    forward o a b n (readCell (eval a b n l)) (readCell (eval a b n r)) p q t =
      six (.node o l r) a b n p q t := by
  rw [forward_eq o (live_cache l a b n) (live_cache r a b n) hp hq ht]
  conv => rhs; rw [six,compile,Code.eval,six_save hp hq ht]
  rfl

theorem live_bound (d : Expr V) (hp : p ∈ hs a) (hq : q ∈ hs b)
    (ht : t ∈ square n) : six d a b n p q t ≤ 2^(leaves d * (a+b)) := by
  obtain ⟨f,rfl⟩ := (histograms_iff _).mp (mem_hs.mp hp).1
  obtain ⟨g,rfl⟩ := (histograms_iff _).mp (mem_hs.mp hq).1
  rw [spec d (f,g) ht,← Plan.table_correct,leaves_eq]
  exact d.plan.entry_bound (f,g) t

/-- Every subset of the admissible increments, for any fixed target. -/
theorem partial_forward (l r : Expr V) (hp : p ∈ hs a) (hq : q ∈ hs b) (ht : t ∈ square n)
    {U : Finset (Step o)} (hu : U ⊆ steps o a b n) :
    (∑ z ∈ U, increment o (readCell (eval a b n l)) (readCell (eval a b n r)) z p q t) ≤
       2^((leaves l + leaves r)*(a+b)) := by
  refine (sum_le_sum_of_subset hu).trans ?_
  simp only [← sum_apply,stream,forward_value o l r hp hq ht]
  exact live_bound (.node o l r) hp hq ht

theorem partial_root (d : Expr V) (ht : t ∈ square n)
    {U : Finset (Hist × Hist)} (hu : U ⊆ accepted a ×ˢ accepted b) :
    (∑ z ∈ U, (a.factorial / hf z.1) * (b.factorial / hf z.2) *
      readCell (eval a b n d) z.1 z.2 t) ≤ 2^(leaves d*(a+b)) := by
  refine (sum_le_sum_of_subset hu).trans ?_
  rw [sum_product]
  change root a b (eval a b n d) t ≤ _
  rw [root_eq d a b ht,compile_eq,Plan.cached_root _ _ _ _ ht,leaves_eq]
  exact root_count_bound _ _ _ _


theorem tri_bound (n : ℕ) : (triangle n).card ≤ (n+1)^2 :=
  (card_filter_le _ _).trans_eq (Outer.square_card n)

theorem grades_bound (n : ℕ) : (grades n).card ≤ (n+1)^4 := by
  rw [grades,card_product,show 4 = 2+2 by rfl,pow_add]
  exact Nat.mul_le_mul (tri_bound n) (tri_bound n)

theorem pair_bound (o : Op) (ha : a ≤ n) (hb : b ≤ n) :
    (trials o a ×ˢ trials o b).card ≤ (n+1)^28 := by
  rw [card_product,show 28 = 14+14 by rfl,pow_add]
  exact Nat.mul_le_mul (trial_bound o ha) (trial_bound o hb)

theorem step_bound (o : Op) (ha : a ≤ n) (hb : b ≤ n) :
    (steps o a b n).card ≤ (n+1)^32 := by
  rw [steps,card_product,card_product,show 32 = 14+(14+4) by rfl,pow_add,pow_add]
  exact Nat.mul_le_mul ((card_filter_le _ _).trans (trial_bound o ha))
    (Nat.mul_le_mul ((card_filter_le _ _).trans (trial_bound o hb)) (grades_bound n))

theorem domain_bound (ha : a ≤ n) (hb : b ≤ n) : (domain a b n).card ≤ (n+1)^10 := by
  rw [domain,card_product,card_product,show 10 = 4+4+2 by rfl,pow_add,pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul (hs_bound ha) (hs_bound hb)) (tri_bound n)

def slots (a b n : ℕ) : Expr V → ℕ
  | .leaf x => (eval a b n (.leaf x)).card
  | .node o l r => slots a b n l + slots a b n r + (eval a b n (.node o l r)).card

theorem slots_nodes (d : Expr V) (ha : a ≤ n) (hb : b ≤ n) :
    slots a b n d ≤ d.nodes * (n+1)^10 := by
  induction d with
  | leaf x => rw [slots,Expr.nodes,one_mul]; exact cache_bound _ ha hb
  | node o l r il ir =>
    rw [slots,Expr.nodes,add_mul,add_mul,one_mul]
    exact Nat.add_le_add (Nat.add_le_add il ir) (cache_bound _ ha hb)

theorem nodes_bound (d : Expr V) : d.nodes ≤ 2*(leaves d+1) := by
  have h := d.nodes_eq
  rw [leaves_eq]
  omega

theorem slots_bound (d : Expr V) (ha : a ≤ leaves d) (hb : b ≤ leaves d) :
    slots a b (leaves d) d ≤ 2*(leaves d+1)^11 := by
  refine (slots_nodes d ha hb).trans ((Nat.mul_le_mul_right _ (nodes_bound d)).trans_eq ?_)
  rw [show 11 = 1 + 10 by rfl,pow_add,pow_one,mul_assoc]

theorem bank_bound (d : Expr V) : (bank d).card ≤ (leaves d+1)^4 := by
  rw [show 4 = 2+2 by rfl,pow_add]
  exact card_biUnion_le.trans (Outer.sum_budget (Outer.shapes_card_le _) fun _ _ =>
    card_image_le.trans (tri_bound _))

/-- One initialization per key. At merges count rejected trials too,
then one visit per score pair for successful trials. -/
def treeVisits (a b n : ℕ) : Expr V → ℕ
  | .leaf _ => (domain a b n).card
  | .node o l r => treeVisits a b n l + treeVisits a b n r +
    ((domain a b n).card + (trials o a ×ˢ trials o b).card + (steps o a b n).card)

theorem tree_bound (d : Expr V) (ha : a ≤ n) (hb : b ≤ n) :
    treeVisits a b n d ≤ d.nodes * (3*(n+1)^32) := by
  have h10 := (domain_bound ha hb).trans (Nat.pow_le_pow_right (show 0 < n+1 from Nat.succ_pos n) (by decide : 10 ≤ 32))
  induction d with
  | leaf x =>
    rw [treeVisits,Expr.nodes,one_mul]
    exact h10.trans (Nat.le_mul_of_pos_left _ (by decide))
  | node o l r il ir =>
    have h28 := (pair_bound o ha hb).trans
      (Nat.pow_le_pow_right (show 0 < n+1 from Nat.succ_pos n) (by decide : 28 ≤ 32))
    rw [treeVisits,Expr.nodes, add_mul,add_mul,one_mul]
    refine Nat.add_le_add (Nat.add_le_add il ir) ?_
    have h32 := step_bound o ha hb
    omega


def rootVisits (a b n : ℕ) := (accepted a ×ˢ accepted b ×ˢ triangle n).card

theorem root_visit_bound (ha : a ≤ n) (hb : b ≤ n) : rootVisits a b n ≤ (n+1)^10 := by
  rw [rootVisits,card_product,card_product,show 10 = 4+(4+2) by rfl,pow_add,pow_add]
  exact Nat.mul_le_mul ((card_filter_le _ _).trans (hs_bound ha))
    (Nat.mul_le_mul ((card_filter_le _ _).trans (hs_bound hb)) (tri_bound n))

def oneShape (d : Expr V) (z : ℕ × ℕ) :=
  treeVisits z.1 z.2 (leaves d) d + rootVisits z.1 z.2 (leaves d)

theorem one_bound (d : Expr V) {z : ℕ × ℕ} (hz : z ∈ types (leaves d)) :
    oneShape d z ≤ 7*(leaves d+1)^33 := by
  have h := types_iff.mp hz
  have ha : z.1 ≤ leaves d := by omega
  have hb : z.2 ≤ leaves d := by omega
  have h1 := (tree_bound d ha hb).trans (Nat.mul_le_mul_right _ (nodes_bound d))
  have h2 := (root_visit_bound ha hb).trans (Nat.pow_le_pow_right
    (show 0 < leaves d+1 from Nat.succ_pos _) (by decide : 10 ≤ 33))
  refine (Nat.add_le_add h1 h2).trans_eq ?_
  rw [show 33 = 32+1 by rfl,pow_succ]
  generalize (leaves d + 1)^32 = w
  ring

/-- Final scan includes rejected shape candidates. -/
def finalVisits (n : ℕ) := ∑ c ∈ outputKeys n, (square c.1).card
theorem final_bound (n : ℕ) : finalVisits n ≤ (n+1)^5 := by
  rw [show 5 = 3+2 by rfl,pow_add]
  refine Outer.sum_budget (Outer.keys_card_le _) fun c hc => ?_
  rw [Outer.square_card]
  exact Nat.pow_le_pow_left (Nat.succ_le_succ (Outer.output_mem.mp hc).1) _

def visits (d : Expr V) :=
  (∑ z ∈ types (leaves d), oneShape d z) + finalVisits (leaves d)

theorem visits_bound (d : Expr V) : visits d ≤ 8*(leaves d+1)^35 := by
  have h := Outer.sum_budget (Outer.shapes_card_le _) (fun _ hz => one_bound d hz)
  have h' := (final_bound (leaves d)).trans (Nat.pow_le_pow_right
    (show 0 < leaves d+1 from Nat.succ_pos _) (by decide : 5 ≤ 35))
  refine (Nat.add_le_add h h').trans_eq ?_
  rw [mul_left_comm _ 7,← pow_add,show 2+33 = 35 by rfl]
  omega

theorem indexed_contract {d : Expr V} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : Supplied G d) :
    solve G d = some (output d) ∧
    (∀ k u s c : ℕ, ((k,u,s),c) ∈ output d ↔ k ≤ Fintype.card V ∧ u ≤ Fintype.card V ∧
      s ≤ u ∧ c = unorderedCount G k u s) ∧
    visits d ≤ 8*(Fintype.card V+1)^35 ∧
    (∀ z ∈ types (Fintype.card V),
      slots z.1 z.2 (Fintype.card V) d ≤ 2*(Fintype.card V+1)^11) ∧
    (bank d).card ≤ (Fintype.card V+1)^4 := by
  have hc := supplied_output h
  refine ⟨hc.2.2.1,hc.2.2.2.2.1,?_⟩
  obtain ⟨hl,ha⟩ := supplied_iff.mp h
  rw [← Outer.order_eq hl ha]
  refine ⟨visits_bound d,?_,bank_bound d⟩
  intro z hz
  have ht := types_iff.mp hz
  exact slots_bound d (by omega) (by omega)
end Path103.Five
