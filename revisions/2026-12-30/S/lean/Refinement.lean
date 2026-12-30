import Families
import NamedInput

namespace Path103.Five
open Geometry State Finset Tables
variable {a b n : ℕ} {o : Op} {p : Hist} {M : Mat}

abbrev Padded (A : Type) (s : Finset A) := {f : A → ℕ // ∀ i, i ∉ s → f i = 0}
def restrictEquiv {A : Type} [DecidableEq A] (s : Finset A) :
    Padded A s ≃ (↥s → ℕ) where
  toFun f i := f.val i.val
  invFun g := ⟨fun i => if h : i ∈ s then g ⟨i,h⟩ else 0,
    fun i hi => dif_neg hi⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ s
    · exact dif_pos hi
    · exact (dif_neg hi).trans (f.property i hi).symm
  right_inv g := funext fun i => dif_pos i.property

theorem live_hist (hp : p ∈ hs a) : ∀ i, i ∉ live → p i = 0 := by
  intro i hi
  have he : i = X := by simpa [live] using hi
  exact he.symm ▸ (mem_hs.mp hp).2

theorem live_mat (hm : M ∈ mats o a) : ∀ z, z ∉ live ×ˢ live → M z = 0 := by
  intro z hz
  apply fibre_zero (mem_mats.mp hm).2
  by_cases hi : z.1 = X
  · simp [tr,hi]
  · have hj : z.2 = X := by simpa [live,hi] using hz
    simp [tr,hj]

theorem factorial_transfer {A : Type} [Fintype A] [DecidableEq A] (s : Finset A)
    (f : Padded A s) : histFact (restrictEquiv s f) = histFact f.val := by
  change (∏ i ∈ s.attach, (f.val i.val).factorial) = _
  rw [prod_attach s (fun i => (f.val i).factorial)]
  exact prod_subset (subset_univ s) fun i _ hi => by rw [f.property i hi,Nat.factorial_zero]

theorem exact_root (hp : p ∈ accepted a) :
    0 < a.factorial / hf p ∧ a.factorial / hf p * hf p = a.factorial := by
  have hx := (mem_hs.mp (mem_filter.mp hp).1).2
  rw [accepted_eq] at hp
  have h := coefficient_exact ((histograms_iff _).mpr ⟨allTrue a,rfl⟩) hp
  rw [hist_true] at h
  rw [hf_eq hx]
  exact h

/-- Paper range [0,n] gives precisely the same passed trials as [0,a].
A legal free entry cannot exceed the total a. -/
def paperTrials (o : Op) (a n : ℕ) := (hs a ×ˢ hs a) ×ˢ grid (↥(free o)) n

theorem paper_bound (o : Op) (ha : a ≤ n) :
    (paperTrials o a n).card ≤ (n+1)^14 := by
  rw [paperTrials,card_product,card_product,show 14 = 4+4+6 by rfl,pow_add,pow_add]
  refine Nat.mul_le_mul (Nat.mul_le_mul (hs_bound ha) (hs_bound ha)) ((grid_card _).trans ?_)
  rw [Fintype.card_coe]
  exact Nat.pow_le_pow_right (Nat.succ_pos _) (by cases o <;> decide)

theorem same_passed (o : Op) (ha : a ≤ n) :
    (paperTrials o a n).filter (valid o) = passed o a := by
  ext z
  simp only [paperTrials,passed,trials,mem_filter,mem_product,mem_grid]
  constructor
  · rintro ⟨⟨hh,_⟩,hv⟩
    refine ⟨⟨hh,fun i => ?_⟩,hv⟩
    have h₁ := (mem_hs.mp hh.1).1
    have ht : ∑ i, project Prod.fst (make o z) i = a := by
      rw [hv.2.1]
      exact (mem_filter.mp h₁).2
    unfold project at ht
    rw [sum_fiberwise] at ht
    have hm : make o z ∈ histograms Cell a := (histograms_iff _).mpr (realize _ ht)
    have hread : encode o (make o z) = z.2 := read_free _ _ _ _
    exact (congrFun hread i).symm.le.trans ((mem_grid _).mp (mem_filter.mp hm).1 i.val)
  · exact fun h => ⟨⟨h.1.1,fun i => (h.1.2 i).trans ha⟩,h.2⟩


/-- A one-label attachment exhausts both margins, even if the
entire free vector vanishes. -/
def one (x : State) : Hist := fun y => if y = x then 1 else 0

theorem attach_control :
    let M := completeM .A (one S) (one D) (fun _ => 0)
    M (S,D) = 1 ∧ M (S,E) = 0 ∧ M (E,D) = 0 ∧ M (E,E) = 0 := by decide

/-- A six-state dead parent really needs all 36 factorials. -/
def deadSample : Mat := fun z =>
  if z = (X,E) then 2 else if z = (E,X) then 1 else 0

theorem dead_control :
    project (tr .U) deadSample X = 3 ∧
    histFact (project (tr .U) deadSample) / histFact deadSample = 3 ∧
    histFact (project (tr .U) deadSample) / mf deadSample = 6 := by decide

end Path103.Five

