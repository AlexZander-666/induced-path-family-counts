import Margins
namespace Path103.Five
open Finset Geometry State Tables
variable {V : Type} {a b n : ℕ} {o : Op} {p q : Hist} {M H : Mat} {t : Grade}

/-- The six-state value is used in the proof only. -/
def six (d : Expr V) (a b n : ℕ) := readCell ((compile d).eval a b n)

theorem spec (d : Expr V) (w : Tables.Slots a b State) (ht : t ∈ square n) :
    six d a b n (multiplicity w.1) (multiplicity w.2) t =
      tally d.plan.run score w t := by
  unfold six
  rw [compile_eq, ← Plan.table_correct]
  exact Plan.cached_table _ w ht

theorem prof {Z : Type} [Fintype Z] (f : Z → ℕ) :
    (profile f).2 ≤ (profile f).1 ∧ (profile f).1 ≤ Fintype.card Z := by
  unfold profile
  refine ⟨card_le_card ?_,card_le_univ _⟩
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, by rw [(mem_filter.mp hi).2]; decide⟩

theorem support (d : Expr V) (hp : p ∈ hs a) (hq : q ∈ hs b) (ht : t ∈ square n)
    (h : six d a b n p q t ≠ 0) : t.2 ≤ t.1 ∧ t.1 ≤ leaves d := by
  obtain ⟨f,rfl⟩ := (histograms_iff _).mp (mem_hs.mp hp).1
  obtain ⟨g,rfl⟩ := (histograms_iff _).mp (mem_hs.mp hq).1
  rw [spec d (f,g) ht] at h
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  have he : score x = t := (mem_filter.mp hx).2.2
  rw [← he,leaves_eq]
  change (profile (hits x)).2 ≤ (profile (hits x)).1 ∧
    (profile (hits x)).1 ≤ Fintype.card d.Z
  exact prof (hits x)

def triangle (n : ℕ) := (square n).filter fun u => u.2 ≤ u.1
def grades (n : ℕ) := triangle n ×ˢ triangle n

def child (L R : GridTable State) (M H : Mat) (w : Grade × Grade) :=
  L (project Prod.fst M) (project Prod.fst H) w.1 *
    R (project Prod.snd M) (project Prod.snd H) w.2

def weight5 (o : Op) (M : Mat) := hf (project (tr o) M) / mf M

theorem exact_weight (hm : M ∈ mats o a) :
    0 < weight5 o M ∧ weight5 o M * mf M = hf (project (tr o) M) := by
  have hp := (project_live hm).2.2
  unfold weight5
  rw [hf_eq (mem_hs.mp hp).2,mf_eq (mem_mats.mp hm).2]
  apply coefficient_exact (mem_hs.mp hp).1 (δ := tr o) (M := M)
  rw [← cut_eq o hp]
  exact mem_filter.mpr ⟨hm,rfl⟩

def target (o : Op) (M H : Mat) (w : Grade × Grade) : Key State :=
  ((project (tr o) M,project (tr o) H),w.1+w.2)

/-- Skip zeros before forming the output address. A contribution is a
single increment at the indicated key, represented by its value function. -/
def push (o : Op) (M H : Mat) (w : Grade × Grade) (v : ℕ) : GridTable State :=
  if v = 0 then 0 else fun p q t =>
    if target o M H w = ((p,q),t) then weight5 o M * weight5 o H * v else 0

def forward (o : Op) (a b n : ℕ) (L R : GridTable State) : GridTable State :=
  ∑ M ∈ mats o a, ∑ H ∈ mats o b, ∑ w ∈ grades n, push o M H w (child L R M H w)

theorem push_val (o : Op) (M H : Mat) (w : Grade × Grade) (v : ℕ) (p q : Hist) (t : Grade) :
    push o M H w v p q t =
    if project (tr o) M = p then
      if project (tr o) H = q then
        if w.1+w.2 = t then weight5 o M * weight5 o H * v else 0
      else 0
    else 0 := by
  by_cases hv : v = 0
  · simp [push,hv]
  · simp [push,hv,target,ite_and]


theorem by_key (o : Op) (hp : p ∈ hs a) (hq : q ∈ hs b)
    (L R : GridTable State) (n : ℕ) (t : Grade) :
    forward o a b n L R p q t =
      ∑ M ∈ Tables.feasible a (tr o) p, ∑ H ∈ Tables.feasible b (tr o) q,
        weight5 o M * weight5 o H *
          ∑ w ∈ grades n with w.1+w.2 = t, child L R M H w := by
  rw [← cut_eq o hp,← cut_eq o hq]
  simp only [forward,sum_apply,push_val,sum_ite_irrel,sum_const_zero,← sum_filter,mul_sum]

def Agrees (d : Expr V) (a b n : ℕ) (L : GridTable State) : Prop :=
  ∀ p ∈ hs a, ∀ q ∈ hs b, ∀ t ∈ square n, L p q t = six d a b n p q t

variable {l r : Expr V} {L R : GridTable State}

theorem split_transport (hl : Agrees l a b n L) (hr : Agrees r a b n R)
    (hm : M ∈ mats o a) (hh : H ∈ mats o b) (ht : t ∈ square n) :
    (∑ w ∈ grades n with w.1+w.2 = t, child L R M H w) =
    ∑ w ∈ splits t, child (six l a b n) (six r a b n) M H w := by
  have ml := project_live hm
  have hlive := project_live hh
  trans ∑ w ∈ grades n with w.1+w.2 = t, child (six l a b n) (six r a b n) M H w
  · refine sum_congr rfl fun w hw => ?_
    have h := mem_product.mp (mem_filter.mp hw).1
    exact congrArg₂ Nat.mul (hl _ ml.1 _ hlive.1 _ (mem_filter.mp h.1).1)
      (hr _ ml.2.1 _ hlive.2.1 _ (mem_filter.mp h.2).1)
  · refine sum_subset (fun w hw => (mem_splits _ _ _).mpr (mem_filter.mp hw).2) ?_
    intro w hw hnot
    apply Classical.byContradiction
    intro h
    obtain ⟨h₁,h₂⟩ := splits_bounded ht hw
    have hn := Nat.mul_ne_zero_iff.mp h
    exact hnot (mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨h₁,(support l ml.1 hlive.1 h₁ hn.1).1⟩,
       mem_filter.mpr ⟨h₂,(support r ml.2.1 hlive.2.1 h₂ hn.2).1⟩⟩,
      (mem_splits _ _ _).mp hw⟩)


theorem forward_eq (o : Op) (hl : Agrees l a b n L) (hr : Agrees r a b n R)
    (hp : p ∈ hs a) (hq : q ∈ hs b) (ht : t ∈ square n) :
    forward o a b n L R p q t =
    gridMerge a b (tr o) (six l a b n) (six r a b n) p q t := by
  rw [by_key o hp hq,gridMerge,← cut_eq o hp,← cut_eq o hq]
  refine sum_congr rfl fun M hm => sum_congr rfl fun H hh => ?_
  obtain ⟨hM,eM⟩ := mem_filter.mp hm
  obtain ⟨hH,eH⟩ := mem_filter.mp hh
  rw [split_transport hl hr hM hH ht, weight5,weight5,eM,eH,
    hf_eq (mem_hs.mp hp).2,hf_eq (mem_hs.mp hq).2,
    mf_eq (mem_mats.mp hM).2,mf_eq (mem_mats.mp hH).2]
  rfl

def domain (a b n : ℕ) := (hs a ×ˢ hs b) ×ˢ triangle n
def cache (a b n : ℕ) (T : GridTable State) : Cache State :=
  (domain a b n).image fun k => (k,T k.1.1 k.1.2 k.2)

theorem read_eq (T : GridTable State) (p q : Hist) (t : Grade) :
    readCell (cache a b n T) p q t =
    if ((p,q),t) ∈ domain a b n then T p q t else 0 := by
  unfold readCell cache
  rw [sum_image (fun _ _ _ _ h => congrArg Prod.fst h)]
  exact sum_ite_eq' _ _ (fun k : Key State => T k.1.1 k.1.2 k.2)

theorem trim {d : Expr V} (h : Agrees d a b n L) :
    Agrees d a b n (readCell (cache a b n L)) := by
  intro p hp q hq t ht
  rw [read_eq]
  split
  · exact h p hp q hq t ht
  · rename_i hn
    exact (Classical.byContradiction fun hv => hn (mem_product.mpr ⟨mem_product.mpr ⟨hp,hq⟩,
      mem_filter.mpr ⟨ht,(support d hp hq ht hv).1⟩⟩) : six d a b n p q t = 0).symm

def eval (a b n : ℕ) : Expr V → Cache State
  | .leaf _ => cache a b n (gridLeaf E S)
  | .node o l r => cache a b n (forward o a b n (readCell (eval a b n l))
      (readCell (eval a b n r)))

theorem six_save (hp : p ∈ hs a) (hq : q ∈ hs b) (ht : t ∈ square n) (T : GridTable State) :
    readCell (save a b n T) p q t = T p q t := by
  obtain ⟨f,rfl⟩ := (histograms_iff _).mp (mem_hs.mp hp).1
  obtain ⟨g,rfl⟩ := (histograms_iff _).mp (mem_hs.mp hq).1
  exact read_save T (f,g) ht

theorem live_cache (d : Expr V) (a b n : ℕ) :
    Agrees d a b n (readCell (eval a b n d)) := by
  induction d with
  | leaf x =>
    rw [eval]
    apply trim
    intro p hp q hq t ht
    rw [six,compile,Code.eval,six_save hp hq ht]
  | node o l r il ir =>
    rw [eval]
    apply trim
    intro p hp q hq t ht
    rw [six,compile,Code.eval,six_save hp hq ht]
    exact forward_eq o il ir hp hq ht


theorem fixed_words (d : Expr V) (w : Tables.Slots a b State)
    (hp : multiplicity w.1 X = 0) (hq : multiplicity w.2 X = 0) (ht : t ∈ square n) :
    readCell (eval a b n d) (multiplicity w.1) (multiplicity w.2) t =
      tally d.plan.run score w t :=
  (live_cache d a b n _ (mem_hs.mpr ⟨(histograms_iff _).mpr ⟨w.1,rfl⟩,hp⟩)
    _ (mem_hs.mpr ⟨(histograms_iff _).mpr ⟨w.2,rfl⟩,hq⟩) _ ht).trans (spec d w ht)

theorem safe_address (hm : M ∈ mats o a) (hh : H ∈ mats o b) {w : Grade × Grade}
    (hw : w ∈ grades n) (hn : leaves l + leaves r ≤ n)
    (h : child (readCell (eval a b n l)) (readCell (eval a b n r)) M H w ≠ 0) :
    target o M H w ∈ domain a b n := by
  have ml := project_live hm
  have hl := project_live hh
  obtain ⟨hw₁,hw₂⟩ := mem_product.mp hw
  have t₁ := (mem_filter.mp hw₁).1
  have t₂ := (mem_filter.mp hw₂).1
  unfold child at h
  rw [live_cache l a b n _ ml.1 _ hl.1 _ t₁,
    live_cache r a b n _ ml.2.1 _ hl.2.1 _ t₂] at h
  have nz := Nat.mul_ne_zero_iff.mp h
  have su := Nat.add_le_add (mem_filter.mp hw₁).2 (mem_filter.mp hw₂).2
  have un := (Nat.add_le_add (support l ml.1 hl.1 t₁ nz.1).2
    (support r ml.2.1 hl.2.1 t₂ nz.2).2).trans hn
  exact mem_product.mpr ⟨mem_product.mpr ⟨ml.2.2,hl.2.2⟩,
    mem_filter.mpr ⟨(square_mem _).mpr ⟨un,su.trans un⟩,su⟩⟩

theorem cache_bound (d : Expr V) (ha : a ≤ n) (hb : b ≤ n) :
    (eval a b n d).card ≤ (n+1)^10 := by
  have h : (domain a b n).card ≤ (n+1)^10 := by
    rw [domain,card_product,card_product,show 10 = 4+4+2 by rfl,pow_add,pow_add]
    apply Nat.mul_le_mul (Nat.mul_le_mul (hs_bound ha) (hs_bound hb))
    exact (card_filter_le _ _).trans (by simp [square,pow_two])
  cases d <;> rw [eval,cache] <;> exact card_image_le.trans h

end Path103.Five
