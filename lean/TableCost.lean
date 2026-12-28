import TableCache

/-! Finite loop domains, scan counts and entry bounds for the histogram program. -/
namespace Path103.Tables
open Finset
variable {a b n : ℕ} {Q : Type*}

private theorem sumBound {α : Type*} {s : Finset α} {f : α → ℕ} {B C : ℕ}
    (hs : s.card ≤ B) (h : ∀ x ∈ s, f x ≤ C) : ∑ x ∈ s, f x ≤ B * C := by
  classical
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right C hs)
  clear hs
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [sum_insert hx, card_insert_of_notMem hx, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih fun i hi ↦ h i (mem_insert_of_mem hi)) (h x (mem_insert_self _ _))

theorem splits_card {t : Grade} (ht : t ∈ square n) :
    (splits t).card ≤ (n+1)^4 := by
  obtain ⟨h₁,h₂⟩ := (square_mem _).mp ht
  have h := Nat.mul_le_mul (Nat.succ_le_succ h₁) (Nat.succ_le_succ h₂)
  unfold splits
  apply (card_filter_le _ _).trans
  simp only [card_product, card_range]
  rw [show 4 = 2 + 2 from rfl, Nat.pow_add, pow_two]
  exact Nat.mul_le_mul h h

def keyCap (q n : ℕ) : ℕ := (n+1)^(q+q+2)
def matrixCap (q n : ℕ) : ℕ := (n+1)^(q*q)
def mergeCap (q n : ℕ) : ℕ :=
  let K := keyCap q n
  let D := matrixCap q n
  K * (D * (D * ((n+1)^4 * (K+K))))

namespace Code
variable [Fintype Q] [DecidableEq Q]

/-- Count the cache rows scanned in all evaluations of the two inner lookups.
Each matrix pair visits each grade split, each lookup traverses its entire cache. -/
def scanNode (a b n : ℕ) (δ : Q × Q → Q) (L R : Cache Q) : ℕ :=
  ∑ k ∈ keys Q a b n, ∑ _ ∈ feasible a δ k.1.1, ∑ _ ∈ feasible b δ k.1.2,
    (splits k.2).card * (L.card + R.card)

theorem scanNode_bound (ha : a ≤ n) (hb : b ≤ n) (δ : Q × Q → Q) (L R : Cache Q)
    (hl : L.card ≤ keyCap (Fintype.card Q) n) (hr : R.card ≤ keyCap (Fintype.card Q) n) :
    scanNode a b n δ L R ≤ mergeCap (Fintype.card Q) n := by
  have aux {m : ℕ} (hm : m ≤ n) (p : Q → ℕ) :
      (feasible m δ p).card ≤ matrixCap (Fintype.card Q) n := by
    apply (feasible_card _ _ _).trans
    rw [matrixCap, Fintype.card_prod]
    exact Nat.pow_le_pow_left (Nat.succ_le_succ hm) _
  unfold scanNode mergeCap
  refine sumBound (keys_bound ha hb) fun k hk ↦ ?_
  refine sumBound (aux ha _) fun _ _ ↦ sumBound (aux hb _) fun _ _ ↦ ?_
  exact Nat.mul_le_mul (splits_card (mem_product.mp hk).2) (Nat.add_le_add hl hr)

def branches : Code Q → ℕ
  | .leaf _ _ => 0
  | .node _ l r => l.branches + r.branches + 1

def scans (a b n : ℕ) : Code Q → ℕ
  | .leaf _ _ => 0
  | .node δ l r => l.scans a b n + r.scans a b n +
    scanNode a b n δ (l.eval a b n) (r.eval a b n)

theorem scans_bound (C : Code Q) (ha : a ≤ n) (hb : b ≤ n) :
    C.scans a b n ≤ C.branches * mergeCap (Fintype.card Q) n := by
  induction C with
  | leaf => simp [scans]
  | node δ l r ihl ihr =>
    rw [scans, branches, Nat.succ_mul, Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add ihl ihr)
      (scanNode_bound ha hb δ _ _ (l.eval_bound ha hb) (r.eval_bound ha hb))

def rootScans (a b n : ℕ) (ok : Q → Bool) (C : Code Q) : ℕ :=
  (feasible a ok (multiplicity (allTrue a))).card *
  ((feasible b ok (multiplicity (allTrue b))).card * (C.eval a b n).card)

theorem rootScans_bound (ok : Q → Bool) (C : Code Q) (ha : a ≤ n) (hb : b ≤ n) :
    C.rootScans a b n ok ≤ (n+1)^Fintype.card Q *
      ((n+1)^Fintype.card Q * keyCap (Fintype.card Q) n) :=
  Nat.mul_le_mul ((feasible_card a ok _).trans (Nat.pow_le_pow_left (Nat.succ_le_succ ha) _))
    (Nat.mul_le_mul ((feasible_card b ok _).trans (Nat.pow_le_pow_left (Nat.succ_le_succ hb) _))
      (C.eval_bound ha hb))

end Code

namespace Plan
variable {Z : Type} [Fintype Z] [DecidableEq Z]

theorem branches_size (T : Plan Q Z) : T.code.branches + 1 = Fintype.card Z := by
  induction T with
  | leaf e s ne =>
    change 0 + 1 = Fintype.card Unit
    exact Fintype.card_unique.symm
  | node δ l r ihl ihr =>
    change l.code.branches + r.code.branches + 1 + 1 = _
    rw [Fintype.card_sum]
    omega

variable [Fintype Q] [DecidableEq Q]

theorem lookup_scans (T : Plan Q Z) (ok : Q → Bool) (ha : a ≤ n) (hb : b ≤ n) :
    T.code.scans a b n + T.code.rootScans a b n ok ≤
      (Fintype.card Z - 1) * mergeCap (Fintype.card Q) n +
      (n+1)^Fintype.card Q * ((n+1)^Fintype.card Q * keyCap (Fintype.card Q) n) := by
  rw [← T.branches_size, Nat.add_sub_cancel]
  exact Nat.add_le_add (T.code.scans_bound ha hb) (T.code.rootScans_bound ok ha hb)

theorem entry_bound (T : Plan Q Z) (p : Slots a b Q) (t : Grade) :
    T.table a b p t ≤ 2^(Fintype.card Z * (a+b)) := by
  rw [table_correct, tally]
  apply (card_le_univ _).trans
  unfold Slots
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_finset, Nat.pow_mul, Nat.pow_add]

theorem stored_bound (T : Plan Q Z) {v : Key Q × ℕ} (hv : v ∈ T.code.eval a b n) :
    v.2 ≤ 2^(Fintype.card Z * (a+b)) := by
  have h : ∃ U, T.code.eval a b n = save a b n U := by
    cases T.code <;> rw [Code.eval] <;> exact ⟨_,rfl⟩
  obtain ⟨U, hU⟩ := h
  rw [hU] at hv
  obtain ⟨⟨⟨p,q⟩, t⟩, hk, rfl⟩ := mem_image.mp hv
  obtain ⟨hpq, ht⟩ := mem_product.mp hk
  obtain ⟨hp, hq⟩ := mem_product.mp hpq
  obtain ⟨x,rfl⟩ := (histograms_iff _).mp hp
  obtain ⟨y,rfl⟩ := (histograms_iff _).mp hq
  have he := T.cached_table (x,y) ht
  rw [hU, read_save U (x,y) ht] at he
  exact Nat.le_trans (Nat.le_of_eq he) (T.entry_bound (x,y) t)

end Plan
end Path103.Tables

#print axioms Path103.Tables.Plan.lookup_scans
#print axioms Path103.Tables.Plan.stored_bound
