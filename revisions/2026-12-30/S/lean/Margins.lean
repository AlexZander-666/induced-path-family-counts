import Result
import TableArithmetic
/-! Five live states are represented by zero extension at X. The trial grids
use only four histogram coordinates and at most six internal coordinates. -/
namespace Path103.Five
open Finset Geometry State Tables
abbrev Hist := State → ℕ
abbrev Cell := State × State
abbrev Mat := Cell → ℕ
def tr (o : Op) (z : Cell) := delta o z.1 z.2
def live := (univ : Finset State).erase X
def inner := live.erase E
def free (o : Op) : Finset Cell :=
  ((univ : Finset Cell).filter fun z =>
    z.1 ≠ E ∧ z.2 ≠ E ∧ tr o z ≠ X ∧ ¬(o = .A ∧ z = (S,D)))
theorem dims : live.card = 5 ∧ inner.card = 4 ∧
    (free .U).card = 4 ∧ (free .J).card = 6 ∧ (free .A).card = 5 := by decide

variable {a b n : ℕ} {o : Op} {p q : Hist} {M : Mat}

theorem fibre_zero {A B : Type} [Fintype A] [DecidableEq B] {d : A → B}
    {f : A → ℕ} {j : B} (h : project d f j = 0) {i : A} (hi : d i = j) :
    f i = 0 :=
  (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h i
    (mem_filter.mpr ⟨mem_univ _,hi⟩)

theorem rows (M : Mat) (i : State) : project Prod.fst M i = ∑ j, M (i,j) := by
  rw [project, sum_filter, Fintype.sum_prod_type, sum_comm]
  simp
theorem cols (M : Mat) (j : State) : project Prod.snd M j = ∑ i, M (i,j) := by
  simp [project, sum_filter, Fintype.sum_prod_type]

def fill (m : ℕ) (f : Hist) : Hist := fun i =>
  if i = E then m - ∑ j ∈ univ.erase E, f j else f i
theorem fill_spec (f g : Hist) (h : ∀ i, i ≠ E → g i = f i) :
    fill (∑ i, f i) g = f := by
  have hsum := sum_congr (s₁ := univ.erase E) rfl
    (fun i hi => h i (mem_erase.mp hi).1)
  funext i
  by_cases hi : i = E
  · simp only [fill, hi, if_true, hsum]
    exact Nat.sub_eq_of_eq_add ((sum_erase_add _ f (mem_univ E)).symm.trans (Nat.add_comm _ _))
  · exact (if_neg hi).trans (h i hi)

def LegalM (o : Op) (M : Mat) := project (tr o) M X = 0
instance (o : Op) (M : Mat) : Decidable (LegalM o M) := by unfold LegalM; infer_instance

theorem forced (h : LegalM .A M) : project Prod.snd M D = M (S,D) := by
  rw [cols]
  exact sum_eq_single_of_mem S (mem_univ _) fun i _ hi =>
    fibre_zero h (i := (i,D)) (by simpa only [tr,not_not] using
      (not_not.mp fun hn => hi ((attach_only i).mp hn) : delta .A i D = X))

def encode (o : Op) (M : Mat) : ↥(free o) → ℕ := fun z => M z.val
def interior (o : Op) (c : Hist) (w : ↥(free o) → ℕ) : Mat := fun z =>
  if o = .A ∧ z = (S,D) then c D else if h : z ∈ free o then w ⟨z,h⟩ else 0

theorem interior_spec (h : LegalM o M) (i j : State) (hi : i ≠ E) (hj : j ≠ E) :
    interior o (project Prod.snd M) (encode o M) (i,j) = M (i,j) := by
  by_cases he : o = .A ∧ (i,j) = (S,D)
  · rw [interior, if_pos he, he.2]
    exact forced (he.1 ▸ h)
  · rw [interior, if_neg he]
    by_cases hd : tr o (i,j) = X
    · rw [dif_neg (show (i,j) ∉ free o from fun hz => (mem_filter.mp hz).2.2.2.1 hd)]
      exact (fibre_zero h hd).symm
    · exact dif_pos (mem_filter.mpr ⟨mem_univ _,hi,hj,hd,he⟩)

/-- First complete column E in each nonempty row. Then complete row E
from the column totals, including the final corner from column E. -/
def completeM (o : Op) (r c : Hist) (w : ↥(free o) → ℕ) : Mat :=
  fun z => fill (c z.2)
    (fun i => fill (r i) (fun j => interior o c w (i,j)) z.2) z.1

theorem recover (h : LegalM o M) :
    completeM o (project Prod.fst M) (project Prod.snd M) (encode o M) = M := by
  funext ⟨i,j⟩
  unfold completeM
  rw [cols]
  refine congrFun (fill_spec (fun k => M (k,j)) _ fun k hk => ?_) i
  rw [rows]
  exact congrFun (fill_spec (fun l => M (k,l)) _ (interior_spec h k · hk)) j

theorem read_free (o : Op) (r c : Hist) (w : ↥(free o) → ℕ) :
    encode o (completeM o r c w) = w := by
  funext z
  obtain ⟨hi,hj,_,hn⟩ := (mem_filter.mp z.property).2
  simp only [encode,completeM,fill,hi,hj,if_false,interior,Prod.mk.eta,hn,
    dif_pos z.property]

theorem margins_zero (h : LegalM o M) :
    project Prod.fst M X = 0 ∧ project Prod.snd M X = 0 := by
  rw [rows,cols]
  exact ⟨sum_eq_zero fun j _ => fibre_zero h (dead_left o j),
    sum_eq_zero fun i _ => fibre_zero h (dead_right o i)⟩

def part (p : Hist) : ↥inner → ℕ := fun i => p i.val
def restore (a : ℕ) (w : ↥inner → ℕ) : Hist :=
  fill a (fun i => if hi : i ∈ inner then w ⟨i,hi⟩ else 0)

theorem restore_spec (hp : p ∈ histograms State a) (hx : p X = 0) :
    restore a (part p) = p := by
  unfold restore
  have ht : ∑ i, p i = a := (mem_filter.mp hp).2
  rw [← ht]
  refine fill_spec p _ fun i hi => ?_
  by_cases hi' : i = X
  · simp [hi',inner,live,hx]
  · exact dif_pos (show i ∈ inner by simp [inner,live,hi,hi'])

def hs (a : ℕ) : Finset Hist :=
  ((grid (↥inner) a).image (restore a)).filter fun p => ∑ i, p i = a

theorem mem_hs : p ∈ hs a ↔ p ∈ histograms State a ∧ p X = 0 := by
  constructor
  · intro hp
    obtain ⟨h,ht⟩ := mem_filter.mp hp
    obtain ⟨w,_,rfl⟩ := mem_image.mp h
    exact ⟨(histograms_iff _).mpr (realize _ ht), by simp [restore,fill,inner,live]⟩
  · rintro ⟨hp,hx⟩
    exact mem_filter.mpr ⟨mem_image.mpr ⟨part p, (mem_grid _).mpr fun i =>
      (mem_grid _).mp (mem_filter.mp hp).1 i.val, restore_spec hp hx⟩, (mem_filter.mp hp).2⟩

def trials (o : Op) (a : ℕ) :=
  (hs a ×ˢ hs a) ×ˢ grid (↥(free o)) a
abbrev Trial (o : Op) := (Hist × Hist) × (↥(free o) → ℕ)
def make (o : Op) (z : Trial o) := completeM o z.1.1 z.1.2 z.2
def valid (o : Op) (z : Trial o) : Prop :=
  LegalM o (make o z) ∧ project Prod.fst (make o z) = z.1.1 ∧ project Prod.snd (make o z) = z.1.2
instance (o : Op) (z : Trial o) : Decidable (valid o z) := by unfold valid; infer_instance
def mats (o : Op) (a : ℕ) := ((trials o a).filter (valid o)).image (make o)

theorem no_duplicates : Set.InjOn (make o) {z | valid o z} := by
  have inv : ∀ z, valid o z →
      ((project Prod.fst (make o z),project Prod.snd (make o z)),encode o (make o z)) = z :=
    fun z hz => Prod.ext (Prod.ext hz.2.1 hz.2.2) (read_free _ _ _ _)
  exact fun z hz w hw h => (inv z hz).symm.trans ((congrArg
    (fun m => ((project Prod.fst m,project Prod.snd m),encode o m)) h).trans (inv w hw))

theorem mem_mats : M ∈ mats o a ↔ M ∈ histograms Cell a ∧ LegalM o M := by
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨ht,hv⟩ := mem_filter.mp hz
    have hp := (mem_hs.mp (mem_product.mp (mem_product.mp ht).1).1).1
    have he : ∑ i, project Prod.fst (make o z) i = a := by
      rw [hv.2.1]
      exact (mem_filter.mp hp).2
    unfold project at he
    rw [sum_fiberwise] at he
    exact ⟨(histograms_iff _).mpr (realize _ he),hv.1⟩
  · rintro ⟨hm,h⟩
    let z : Trial o := ((project Prod.fst M,project Prod.snd M),encode o M)
    have hz : make o z = M := recover h
    have ht : z ∈ trials o a :=
      mem_product.mpr ⟨mem_product.mpr
        ⟨mem_hs.mpr ⟨project_mem _ hm,(margins_zero h).1⟩,
         mem_hs.mpr ⟨project_mem _ hm,(margins_zero h).2⟩⟩,
        (mem_grid _).mpr fun i => (mem_grid _).mp (mem_filter.mp hm).1 i.val⟩
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨ht,by
      unfold valid
      rw [hz]
      exact ⟨h,rfl,rfl⟩⟩,hz⟩

theorem cut_eq (o : Op) (hp : p ∈ hs a) :
    (mats o a).filter (fun M => project (tr o) M = p) = Tables.feasible a (tr o) p := by
  ext M
  rw [mem_filter,mem_mats]
  exact ⟨fun h => mem_filter.mpr ⟨(mem_filter.mp h.1.1).1,h.2⟩,fun h =>
    ⟨⟨feasible_hist (mem_hs.mp hp).1 h,
      (congrFun (mem_filter.mp h).2 X).trans (mem_hs.mp hp).2⟩,(mem_filter.mp h).2⟩⟩

theorem project_live (hm : M ∈ mats o a) :
    project Prod.fst M ∈ hs a ∧ project Prod.snd M ∈ hs a ∧ project (tr o) M ∈ hs a := by
  obtain ⟨h,l⟩ := mem_mats.mp hm
  exact ⟨mem_hs.mpr ⟨project_mem _ h,(margins_zero l).1⟩,
    mem_hs.mpr ⟨project_mem _ h,(margins_zero l).2⟩,mem_hs.mpr ⟨project_mem _ h,l⟩⟩

def hf (p : Hist) := ∏ i ∈ live, (p i).factorial
def mf (M : Mat) := ∏ z ∈ live ×ˢ live, (M z).factorial

theorem hf_eq (hx : p X = 0) : hf p = histFact p := by
  refine prod_subset (subset_univ live) fun i _ hi => ?_
  simp only [live,mem_erase,mem_univ,and_true,not_not] at hi
  rw [hi,hx,Nat.factorial_zero]

theorem mf_eq (h : LegalM o M) : mf M = histFact M := by
  refine prod_subset (subset_univ (live ×ˢ live)) fun z _ hz => ?_
  have hzero : M z = 0 := by
    apply fibre_zero h
    by_cases hi : z.1 = X
    · simp [tr,hi]
    · have hj : z.2 = X := by simpa [live,hi] using hz
      simp [tr,hj]
  rw [hzero,Nat.factorial_zero]

theorem hs_bound (ha : a ≤ n) : (hs a).card ≤ (n+1)^4 := by
  refine (card_filter_le _ _).trans (card_image_le.trans ((grid_card _).trans ?_))
  rw [Fintype.card_coe,dims.2.1]
  exact Nat.pow_le_pow_left (Nat.succ_le_succ ha) _

theorem trial_bound (o : Op) (ha : a ≤ n) : (trials o a).card ≤ (n+1)^14 := by
  rw [trials,card_product,card_product,show 14 = 4+4+6 by rfl,pow_add,pow_add]
  refine Nat.mul_le_mul (Nat.mul_le_mul (hs_bound ha) (hs_bound ha)) ((grid_card _).trans ?_)
  rw [Fintype.card_coe]
  apply (Nat.pow_le_pow_left (Nat.succ_le_succ ha) _).trans
  exact Nat.pow_le_pow_right (Nat.succ_pos _) (by cases o <;> decide)

end Path103.Five
