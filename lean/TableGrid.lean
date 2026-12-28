import TableVertices
import Mathlib.Data.Fintype.Sigma

/-! Bounded matrix enumeration and a purely histogram-indexed recurrence. -/
namespace Path103.Tables
open Finset Equiv
open scoped Classical

variable {n a b : ℕ} {A B Q : Type*}

section Grid
variable [Fintype A] [DecidableEq A]

def grid (A : Type*) [Fintype A] [DecidableEq A] (n : ℕ) : Finset (A → ℕ) :=
  (univ : Finset (A → Fin (n+1))).image fun x i ↦ (x i).val

theorem grid_card (n : ℕ) : (grid A n).card ≤ (n+1) ^ Fintype.card A := by
  apply card_image_le.trans
  simp

theorem mem_grid (v : A → ℕ) : v ∈ grid A n ↔ ∀ i, v i ≤ n := by
  constructor
  · intro h
    obtain ⟨x, _, rfl⟩ := mem_image.mp h
    exact fun i ↦ Nat.le_of_lt_succ (x i).isLt
  · intro h
    exact mem_image.mpr ⟨fun i ↦ ⟨v i, Nat.lt_succ_of_le (h i)⟩, mem_univ _, rfl⟩

theorem hist_mem (p : Fin n → A) : multiplicity p ∈ grid A n := by
  refine (mem_grid _).mpr fun i ↦ ?_
  exact (Fintype.card_subtype_le (fun j ↦ p j = i)).trans_eq (Fintype.card_fin n)

theorem hist_total (p : Fin n → A) : ∑ i, multiplicity p i = n := by
  simpa only [Fintype.card_sigma, multiplicity, Fintype.card_fin] using
    Fintype.card_congr (sigmaFiberEquiv p)

theorem realize (M : A → ℕ) (h : ∑ i, M i = n) : ∃ p : Fin n → A, multiplicity p = M := by
  let T := Σ c, Fin (M c)
  have hc : Fintype.card T = n := by simp [T, Fintype.card_sigma, h]
  let e : Fin n ≃ T := (Fintype.equivFinOfCardEq hc).symm
  let v : T → A := Sigma.fst
  refine ⟨v ∘ e, funext fun i ↦ ?_⟩
  rw [precompose_hist]
  have eq : multiplicity v i = ∑ x : T, if x.1 = i then 1 else 0 := by
    rw [multiplicity, Fintype.card_subtype, card_filter]
  rw [eq, Fintype.sum_sigma]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp
  · intro j _ hji
    simp [hji]

variable [DecidableEq B]

def project (δ : A → B) (M : A → ℕ) (j : B) : ℕ :=
  ∑ i with δ i = j, M i

theorem project_hist (δ : A → B) (p : Fin n → A) :
    project δ (multiplicity p) = multiplicity (δ ∘ p) := by
  funext j
  unfold project
  simp only [multiplicity, Fintype.card_subtype]
  rw [sum_card_fiberwise_eq_card_filter]
  simp only [mem_filter, mem_univ, true_and, Function.comp_apply]

def feasible (n : ℕ) (δ : A → B) [Fintype B] (p : B → ℕ) : Finset (A → ℕ) :=
  (grid A n).filter fun M ↦ project δ M = p

variable [Fintype B]

theorem feasible_card (n : ℕ) (δ : A → B) (p : B → ℕ) :
    (feasible n δ p).card ≤ (n+1) ^ Fintype.card A :=
  (card_filter_le _ _).trans (grid_card _)

theorem matrices_feasible (δ : A → B) (p : Fin n → B) :
    matrices δ p = feasible n δ (multiplicity p) := by
  ext M
  constructor
  · intro h
    obtain ⟨r, hr, rfl⟩ := mem_image.mp h
    have hp : δ ∘ r = p := funext (mem_filter.mp hr).2
    exact mem_filter.mpr ⟨hist_mem r, (project_hist δ r).trans (congrArg multiplicity hp)⟩
  · intro h
    have hp : project δ M = multiplicity p := (mem_filter.mp h).2
    have ht : ∑ i, M i = n := by
      rw [← sum_fiberwise univ δ M]
      change ∑ j, project δ M j = n
      rw [hp, hist_total]
    obtain ⟨q, hq⟩ := realize M ht
    have he : multiplicity p = multiplicity (δ ∘ q) := by
      rw [← project_hist, hq, hp]
    obtain ⟨e, he⟩ := perm_of_hist he
    refine mem_image.mpr ⟨q ∘ e, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · exact fun i ↦ (congrFun he i).symm
    · exact (funext (precompose_hist q e)).trans hq

end Grid

abbrev GridTable (Q : Type*) := (Q → ℕ) → (Q → ℕ) → Grade → ℕ

section GridTable
variable [Fintype Q] [DecidableEq Q]

def onWords (a b : ℕ) (T : GridTable Q) (p : Slots a b Q) : Grade → ℕ :=
  T (multiplicity p.1) (multiplicity p.2)

def supported (e s : Q) (p : Q → ℕ) : Prop := ∀ i, p i ≠ 0 → i = e ∨ i = s

instance supportedDec (e s : Q) (p : Q → ℕ) : Decidable (supported e s p) := by
  unfold supported
  infer_instance

omit [Fintype Q] in
theorem supported_iff (e s : Q) (p : Fin n → Q) :
    supported e s (multiplicity p) ↔ ∀ i, p i = e ∨ p i = s := by
  constructor
  · intro h i
    apply h
    exact (Fintype.card_pos_iff.mpr ⟨⟨i, rfl⟩⟩).ne'
  · intro h i hi
    obtain ⟨⟨j, hj⟩⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hi)
    exact hj ▸ h j

def gridLeaf (e s : Q) : GridTable Q := fun p q t ↦
  let k := p s + q s * 2
  if (supported e s p ∧ supported e s q) ∧
    (if 0 < k then 1 else 0, if k = 1 then 1 else 0) = t then 1 else 0

theorem gridLeaf_correct (a b : ℕ) (e s : Q) :
    onWords a b (gridLeaf e s) = leafTable e s := by
  funext p t
  simp only [onWords, gridLeaf, leafTable, leafGrade, supported_iff]
  rfl

def gridMerge (a b : ℕ) (δ : Q × Q → Q) (L R : GridTable Q) : GridTable Q :=
  fun p q t ↦ ∑ M ∈ feasible a δ p, ∑ H ∈ feasible b δ q,
    (histFact p / histFact M) * (histFact q / histFact H) *
      ∑ w ∈ splits t, L (project Prod.fst M) (project Prod.fst H) w.1 *
        R (project Prod.snd M) (project Prod.snd H) w.2

omit [Fintype Q] in
theorem project_rep [Fintype A] [DecidableEq A] [DecidableEq B]
    (δ : A → Q) (p : Fin n → Q) (M : ↥(matrices δ p)) (f : A → B) :
    multiplicity (f ∘ representative δ p M) = project f M.val := by
  rw [← project_hist, (rep_spec δ p M).2]

theorem gridMerge_correct (a b : ℕ) (δ : Q × Q → Q) (L R : GridTable Q) :
    onWords a b (gridMerge a b δ L R) =
      mergeTable δ (onWords a b L) (onWords a b R) := by
  funext p t
  simp only [onWords, gridMerge, mergeTable, mapSlots, project_rep]
  simp only [← matrices_feasible]
  rw [← sum_attach]
  refine sum_congr rfl fun M _ ↦ ?_
  rw [← sum_attach]

def gridRoot (a b : ℕ) (ok : Q → Bool) (T : GridTable Q) (t : Grade) : ℕ :=
  ∑ M ∈ feasible a ok (multiplicity (allTrue a)),
    ∑ H ∈ feasible b ok (multiplicity (allTrue b)),
      (a.factorial / histFact M) * (b.factorial / histFact H) * T M H t

theorem gridRoot_correct (a b : ℕ) (ok : Q → Bool) (T : GridTable Q) :
    gridRoot a b ok T = acceptTable ok (onWords a b T) := by
  funext t
  simp only [gridRoot, acceptTable, onWords, (rep_spec _ _ _).2]
  simp only [← matrices_feasible]
  rw [← sum_attach]
  refine sum_congr rfl fun M _ ↦ ?_
  rw [← sum_attach]

end GridTable

end Path103.Tables

#print axioms Path103.Tables.realize
#print axioms Path103.Tables.matrices_feasible
#print axioms Path103.Tables.feasible_card
#print axioms Path103.Tables.gridMerge_correct
#print axioms Path103.Tables.gridRoot_correct
