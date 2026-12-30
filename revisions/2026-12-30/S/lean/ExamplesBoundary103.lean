import Families
import Refinement

/-! Boundary cells and the distinction between the two factorial domains. -/
namespace Path103.Examples
open Finset Geometry State Five Tables
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in
theorem onlySingletons (h : ∀ v w, ¬ G.Adj v w) :
    Function.Bijective (singletonPath G) := by
  refine ⟨fun _ _ e => singleton_injective (congrArg Subtype.val e), ?_⟩
  rintro ⟨A, ha, e, he⟩
  have hc : A.card ≤ 1 := by
    by_contra! hg
    let i : Fin A.card := ⟨0, by omega⟩
    let j : Fin A.card := ⟨1, by omega⟩
    exact h _ _ ((he i j).mpr (.inl rfl))
  obtain ⟨x, hx⟩ := card_eq_one.mp (le_antisymm hc (card_pos.mpr ha))
  exact ⟨x, Subtype.ext hx.symm⟩

theorem singlesProfile (G : SimpleGraph V) (A : Finset V) :
    setProfile Subtype.val (A.image (singletonPath G)) = (A.card, A.card) := by
  have hinj : Function.Injective (singletonPath G) :=
    fun _ _ e => singleton_injective (congrArg Subtype.val e)
  have hits (x : V) :
      ((A.image (singletonPath G)).filter fun P => x ∈ P.val).card =
        if x ∈ A then 1 else 0 := by
    rw [filter_image, card_image_of_injective _ hinj]
    simp only [singletonPath, mem_singleton]
    rw [filter_eq]
    split <;> simp
  simp [setProfile, profile, hits, apply_ite (fun n : ℕ => 0 < n)]

theorem edgeless (h : ∀ v w, ¬ G.Adj v w) (k u s : ℕ) :
    unorderedCount G k u s =
      if u = k ∧ s = k then (Fintype.card V).choose k else 0 := by
  let e := Equiv.ofBijective _ (onlySingletons h)
  let B := (univ : Finset V).powersetCard k
  have hc : (if u = k ∧ s = k then B else ∅).card =
      if u = k ∧ s = k then (Fintype.card V).choose k else 0 := by
    split <;> simp [B, card_powersetCard]
  rw [← hc, unorderedCount]
  symm
  apply card_equiv e.finsetCongr
  intro A
  have ha : e.finsetCongr A = A.image (singletonPath G) := by
    rw [Equiv.finsetCongr_apply, map_eq_image]; rfl
  rw [mem_filter, ha, singlesProfile, card_image_of_injective _ (onlySingletons h).1]
  split <;> simp only [B, mem_powersetCard, subset_univ, mem_univ, notMem_empty,
    true_and, Prod.mk.injEq] <;> grind

theorem edgeless_support (h : ∀ v w, ¬ G.Adj v w) (k u s : ℕ) :
    0 < unorderedCount G k u s ↔ k ≤ Fintype.card V ∧ u = k ∧ s = k := by
  rw [edgeless h]
  split
  · rename_i he
    exact ⟨fun hp => ⟨le_of_not_gt fun hl => (Nat.choose_eq_zero_of_lt hl).not_gt hp, he⟩,
      fun hh => Nat.choose_pos hh.1⟩
  · omega

def twiceXE : Mat := fun z => if z = (X,E) then 2 else 0

theorem denominator_minimal (M : Mat) (h : ∑ z, M z ≤ 1) :
    histFact M = 1 ∧ mf M = 1 := by
  have hf (z : Cell) : (M z).factorial = 1 :=
    Nat.factorial_eq_one.mpr ((single_le_sum (f := M) (fun _ _ => Nat.zero_le _)
      (mem_univ z)).trans h)
  exact ⟨prod_eq_one (fun z _ => hf z), prod_eq_one (fun z _ => hf z)⟩

theorem two_dead :
    (∑ z, twiceXE z) = 2 ∧ project (tr .U) twiceXE X = 2 ∧
    histFact (project (tr .U) twiceXE) = 2 ∧ histFact twiceXE = 2 ∧ mf twiceXE = 1 ∧
    histFact (project (tr .U) twiceXE) / histFact twiceXE = 1 ∧
    histFact (project (tr .U) twiceXE) / mf twiceXE = 2 := by decide

def diagES : Mat := fun z => if z = (E,E) ∨ z = (S,S) then 1 else 0
def crossES : Mat := fun z => if z = (E,S) ∨ z = (S,E) then 1 else 0

theorem same_margins :
    (∀ q, project Prod.fst diagES q = project Prod.fst crossES q ∧
      project Prod.snd diagES q = project Prod.snd crossES q ∧
      project Prod.fst diagES q = (if q = E ∨ q = S then 1 else 0) ∧
      project Prod.snd diagES q = (if q = E ∨ q = S then 1 else 0)) ∧
    LegalM .U diagES ∧ LegalM .U crossES ∧
    project (tr .U) diagES E = 1 ∧ project (tr .U) diagES D = 1 ∧
    project (tr .U) crossES S = 2 ∧
    hf (project (tr .U) diagES) / mf diagES = 1 ∧
    hf (project (tr .U) crossES) / mf crossES = 2 := by decide

end
end Path103.Examples
