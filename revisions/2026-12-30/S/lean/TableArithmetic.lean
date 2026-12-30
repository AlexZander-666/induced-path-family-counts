import TableCost

/-! Bounds for the positive arithmetic of the two-class recurrence. -/
namespace Path103.Tables
open Finset
variable {a b n : ℕ} {A B Q : Type*}

theorem subsum {s t : Finset A} (hs : s ⊆ t) (f : A → ℕ) :
    ∑ x ∈ s, f x ≤ ∑ x ∈ t, f x := by
  classical
  rw [← sum_sdiff hs]
  exact Nat.le_add_left _ _

theorem bounded_sum {s : Finset A} {f : A → ℕ} {C : ℕ} (h : ∀ x ∈ s, f x ≤ C) :
    ∑ x ∈ s, f x ≤ s.card * C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [sum_insert hx, card_insert_of_notMem hx, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih fun i hi ↦ h i (mem_insert_of_mem hi)) (h x (mem_insert_self _ _))

theorem fact_power (n : ℕ) : n.factorial ≤ 2^(n*n) := by
  rw [Nat.pow_mul]
  exact (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)

theorem bit_cap {v d : ℕ} (h : v ≤ 2^d) : v < 2^(d+1) := by
  rw [Nat.pow_succ]
  have hp : 0 < 2^d := Nat.pow_pos (by decide)
  omega

section Hist
variable [Fintype A] [DecidableEq A]

/-- Before rejection, even an invalid grid point has bounded projection sums. -/
theorem candidate_sum {M : A → ℕ} (h : M ∈ grid A n) (S : Finset A) :
    ∑ i ∈ S, M i ≤ Fintype.card A * n :=
  (bounded_sum (fun i _ ↦ (mem_grid _).mp h i)).trans
    (Nat.mul_le_mul_right _ (card_le_univ _))

theorem histFact_bound {p : A → ℕ} (h : p ∈ histograms A a) :
    histFact p ≤ a.factorial := by
  obtain ⟨r, rfl⟩ := (histograms_iff _).mp h
  have hc := root_factor r
  rw [Fintype.card_fin] at hc
  refine Nat.le_trans (Nat.le_mul_of_pos_left _ ?_) (Nat.le_of_eq hc)
  exact card_pos.mpr ⟨r, mem_filter.mpr ⟨mem_univ _,fun _ ↦ rfl⟩⟩

/-- Each partial factorial product, not only the final denominator. -/
theorem fact_partial {p : A → ℕ} (h : p ∈ histograms A a) (S : Finset A) :
    ∏ i ∈ S, (p i).factorial ≤ a.factorial := by
  apply Nat.le_trans _ (histFact_bound h)
  unfold histFact
  rw [← prod_sdiff (subset_univ S)]
  exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero
    (prod_ne_zero_iff.mpr fun _ _ ↦ (Nat.factorial_pos _).ne'))

theorem hist_partial {p : A → ℕ} (h : p ∈ histograms A a) (S : Finset A) :
    ∑ i ∈ S, p i ≤ a :=
  (subsum (subset_univ S) p).trans_eq (mem_filter.mp h).2

theorem project_mem [Fintype B] [DecidableEq B] (δ : A → B)
    {M : A → ℕ} (h : M ∈ histograms A a) : project δ M ∈ histograms B a := by
  obtain ⟨q,rfl⟩ := (histograms_iff _).mp h
  rw [project_hist]
  exact (histograms_iff _).mpr ⟨_,rfl⟩

variable [Fintype B] [DecidableEq B]

theorem feasible_hist {δ : A → B} {p : B → ℕ} {M : A → ℕ}
    (hp : p ∈ histograms B a) (hM : M ∈ feasible a δ p) : M ∈ histograms A a := by
  obtain ⟨r,rfl⟩ := (histograms_iff _).mp hp
  rw [← matrices_feasible] at hM
  obtain ⟨q,_,h⟩ := mem_image.mp hM
  exact (histograms_iff _).mpr ⟨q,h⟩

/-- Every feasible matrix has a positive coefficient and the division is exact. -/
theorem coefficient_exact {δ : A → B} {p : B → ℕ} {M : A → ℕ}
    (hp : p ∈ histograms B a) (hM : M ∈ feasible a δ p) :
    0 < histFact p / histFact M ∧
    (histFact p / histFact M) * histFact M = histFact p := by
  obtain ⟨r,rfl⟩ := (histograms_iff _).mp hp
  rw [← matrices_feasible] at hM
  let m : ↥(matrices δ r) := ⟨M,hM⟩
  let q := representative δ r m
  obtain ⟨hq,hm⟩ := rep_spec δ r m
  have hδ : δ ∘ q = r := funext (mem_filter.mp hq).2
  have hf : (placements δ r q).card * histFact M = histFact (multiplicity r) := by
    change _ * histFact m.val = _
    rw [← hm]
    exact pairing_factor δ r q (by rw [hδ]; exact fun _ ↦ rfl)
  have hn : 0 < histFact M :=
    Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun _ _ ↦ (Nat.factorial_pos _).ne')
  rw [← hf, Nat.mul_div_cancel _ hn]
  refine ⟨card_pos.mpr ⟨q, ?_⟩,rfl⟩
  simp only [placements, mem_filter, mem_univ, true_and]
  exact ⟨fun i ↦ congrFun hδ i,fun _ ↦ trivial⟩

omit [DecidableEq A] in
theorem two_factors {p q : B → ℕ} (hp : p ∈ histograms B a) (hq : q ∈ histograms B b)
    (M H : A → ℕ) :
    (histFact p / histFact M) * (histFact q / histFact H) ≤ 2^(a*a + b*b) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul ((Nat.div_le_self _ _).trans ((histFact_bound hp).trans (fact_power a)))
    ((Nat.div_le_self _ _).trans ((histFact_bound hq).trans (fact_power b)))

end Hist

section Merge
variable [Fintype Q] [DecidableEq Q]

/-- Unweighted convolution over any subset of grade splits. -/
def conv (L R : GridTable Q) (M H : Q × Q → ℕ) (D : Finset (Grade × Grade)) : ℕ :=
  ∑ w ∈ D, L (project Prod.fst M) (project Prod.fst H) w.1 *
    R (project Prod.snd M) (project Prod.snd H) w.2

def term (L R : GridTable Q) (p q : Q → ℕ) (t : Grade) (M H : Q × Q → ℕ) : ℕ :=
  (histFact p / histFact M) * (histFact q / histFact H) * conv L R M H (splits t)

/-- Arbitrary subsets of the outer or inner matrix loop are dominated by the complete cell. -/
theorem partial_merge (δ : Q × Q → Q) (L R : GridTable Q) (p q : Q → ℕ) (t : Grade)
    {S : Finset (Q × Q → ℕ)} (hs : S ⊆ feasible a δ p)
    {U : Finset (Q × Q → ℕ)} (hu : U ⊆ feasible b δ q) :
    ∑ M ∈ S, ∑ H ∈ U, term L R p q t M H ≤ gridMerge a b δ L R p q t := by
  let f := term L R p q t
  change (∑ M ∈ S, ∑ H ∈ U, f M H) ≤ (∑ M ∈ feasible a δ p, ∑ H ∈ feasible b δ q, f M H)
  apply Nat.le_trans (subsum hs (fun M ↦ ∑ H ∈ U, f M H))
  rw [sum_comm, sum_comm (s := feasible a δ p) (t := feasible b δ q)]
  exact subsum hu _

theorem term_bound (δ : Q × Q → Q) (L R : GridTable Q) {p q : Q → ℕ} (t : Grade)
    {M H : Q × Q → ℕ} (hm : M ∈ feasible a δ p) (hh : H ∈ feasible b δ q) :
    term L R p q t M H ≤ gridMerge a b δ L R p q t := by
  simpa only [sum_singleton] using
    partial_merge δ L R p q t (singleton_subset_iff.mpr hm) (singleton_subset_iff.mpr hh)

theorem partial_conv (δ : Q × Q → Q) (L R : GridTable Q) {p q : Q → ℕ} {t : Grade}
    (hp : p ∈ histograms Q a) (hq : q ∈ histograms Q b)
    {M H : Q × Q → ℕ} (hm : M ∈ feasible a δ p) (hh : H ∈ feasible b δ q)
    {D : Finset (Grade × Grade)} (hd : D ⊆ splits t) :
    conv L R M H D ≤ gridMerge a b δ L R p q t := by
  have c : conv L R M H D ≤ conv L R M H (splits t) := subsum hd _
  refine c.trans (Nat.le_trans ?_ (term_bound δ L R t hm hh))
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (coefficient_exact hp hm).1
    (coefficient_exact hq hh).1)

theorem product_bound (δ : Q × Q → Q) (L R : GridTable Q) {p q : Q → ℕ} {t : Grade}
    (hp : p ∈ histograms Q a) (hq : q ∈ histograms Q b)
    {M H : Q × Q → ℕ} (hm : M ∈ feasible a δ p) (hh : H ∈ feasible b δ q)
    {w : Grade × Grade} (hw : w ∈ splits t) :
    L (project Prod.fst M) (project Prod.fst H) w.1 *
      R (project Prod.snd M) (project Prod.snd H) w.2 ≤ gridMerge a b δ L R p q t := by
  simpa only [conv, sum_singleton] using
    partial_conv δ L R hp hq hm hh (singleton_subset_iff.mpr hw)

/-- Saving the parent cell and looking it up recovers exactly the raw merge expression. -/
theorem actual_merge {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (δ : Q × Q → Q) (L : Plan Q V) (R : Plan Q W) {p q : Q → ℕ} {t : Grade}
    (hp : p ∈ histograms Q a) (hq : q ∈ histograms Q b) (ht : t ∈ square n) :
    gridMerge a b δ (readCell (L.code.eval a b n)) (readCell (R.code.eval a b n)) p q t ≤
      2^((Fintype.card V + Fintype.card W) * (a+b)) := by
  obtain ⟨x,rfl⟩ := (histograms_iff _).mp hp
  obtain ⟨y,rfl⟩ := (histograms_iff _).mp hq
  let T := Plan.node δ L R
  have he := T.cached_table (x,y) ht
  change onWords a b (readCell ((Code.node δ L.code R.code).eval a b n)) (x,y) t = _ at he
  rw [Code.eval, read_save _ _ ht] at he
  rw [← Fintype.card_sum]
  exact Nat.le_trans (Nat.le_of_eq he) (T.entry_bound (x,y) t)

end Merge

section Partial
variable [Fintype Q] [DecidableEq Q]

/-- Every partial sum in either matrix loop and every partial inner convolution has
the same bit bound as the complete cell, including when the target count vanishes. -/
theorem actual_partials {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (δ : Q × Q → Q) (L : Plan Q V) (R : Plan Q W) {p q : Q → ℕ} {t : Grade}
    (hp : p ∈ histograms Q a) (hq : q ∈ histograms Q b) (ht : t ∈ square n) :
    let l := readCell (L.code.eval a b n)
    let r := readCell (R.code.eval a b n)
    let d := (Fintype.card V + Fintype.card W) * (a+b) + 1
    (∀ S ⊆ feasible a δ p, ∀ U ⊆ feasible b δ q,
      (∑ M ∈ S, ∑ H ∈ U, term l r p q t M H) < 2^d) ∧
    (∀ M ∈ feasible a δ p, ∀ H ∈ feasible b δ q,
      ∀ D ⊆ splits t, conv l r M H D < 2^d) := by
  have hc := actual_merge δ L R hp hq ht
  exact ⟨fun _ hs _ hu ↦ bit_cap ((partial_merge δ _ _ p q t hs hu).trans hc),
    fun _ hm _ hh _ hd ↦ bit_cap ((partial_conv δ _ _ hp hq hm hh hd).trans hc)⟩

variable {V : Type} [Fintype V] [DecidableEq V]

theorem partial_read (T : Plan Q V) {p q : Q → ℕ} {t : Grade}
    (hp : p ∈ histograms Q a) (hq : q ∈ histograms Q b) (ht : t ∈ square n)
    (S : Cache Q) (hs : S ⊆ T.code.eval a b n) :
    readCell S p q t < 2^(Fintype.card V * (a+b) + 1) := by
  obtain ⟨x,rfl⟩ := (histograms_iff _).mp hp
  obtain ⟨y,rfl⟩ := (histograms_iff _).mp hq
  have hm : readCell S (multiplicity x) (multiplicity y) t ≤
      onWords a b (readCell (T.code.eval a b n)) (x,y) t := subsum hs _
  rw [T.cached_table _ ht] at hm
  exact bit_cap (hm.trans (T.entry_bound (x,y) t))

theorem root_count_bound (ok : Finset V → Bool) (a b : ℕ) (t : Grade) :
    rootCount a b ok t ≤ 2^(Fintype.card V * (a+b)) := by
  unfold rootCount
  apply (card_le_univ _).trans
  unfold Slots
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_finset, Nat.pow_mul, Nat.pow_add]

theorem partial_root (T : Plan Q V) (ok : Q → Bool) {t : Grade} (ht : t ∈ square n)
    {S : Finset (Q → ℕ)} (hs : S ⊆ feasible a ok (multiplicity (allTrue a)))
    {U : Finset (Q → ℕ)} (hu : U ⊆ feasible b ok (multiplicity (allTrue b))) :
    (∑ M ∈ S, ∑ H ∈ U, (a.factorial / histFact M) * (b.factorial / histFact H) *
      readCell (T.code.eval a b n) M H t) < 2^(Fintype.card V * (a+b) + 1) := by
  have h := root_count_bound (ok ∘ T.run) a b t
  rw [← T.cached_root a b ok ht] at h
  apply bit_cap
  refine Nat.le_trans ?_ h
  unfold Code.count gridRoot
  let f := fun M H ↦ (a.factorial / histFact M) * (b.factorial / histFact H) *
    readCell (T.code.eval a b n) M H t
  apply Nat.le_trans (subsum hs (fun M ↦ ∑ H ∈ U, f M H))
  rw [sum_comm, sum_comm (s := feasible a ok (multiplicity (allTrue a)))
    (t := feasible b ok (multiplicity (allTrue b)))]
  exact subsum hu _

end Partial
end Path103.Tables

#print axioms Path103.Tables.candidate_sum
#print axioms Path103.Tables.fact_power
#print axioms Path103.Tables.fact_partial
#print axioms Path103.Tables.project_mem
#print axioms Path103.Tables.coefficient_exact
#print axioms Path103.Tables.two_factors
#print axioms Path103.Tables.product_bound
#print axioms Path103.Tables.actual_partials
#print axioms Path103.Tables.partial_read
#print axioms Path103.Tables.partial_root
