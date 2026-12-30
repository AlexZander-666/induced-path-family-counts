import CycleEval
import Formula
import Mathlib.GroupTheory.Perm.Centralizer

/-! Count the two conjugacy classes without listing permutations. -/
namespace Path103.Examples
open Finset Equiv Equiv.Perm
open scoped Classical
noncomputable section

def classSix (m : Multiset ℕ) := (univ : Finset (Perm (Fin 6))).filter (·.cycleType = m)

theorem sizes_six :
    (classSix {2,4}).card = 15 * 6 ∧ (classSix {3,3}).card = 10 * 4 ∧
    Cycles.d 6 2 = 130 ∧ Cycles.d 6 2 = (classSix {2,4}).card + (classSix {3,3}).card := by
  have h24 : (classSix {2,4}).card = 15 * 6 := by
    rw [classSix, card_of_cycleType]
    simp [Multiset.count_cons]
    decide
  have h33 : (classSix {3,3}).card = 10 * 4 := by
    rw [classSix, card_of_cycleType]
    simp [Multiset.count_cons]
    decide
  rw [h24,h33,← Cycles.evalD_eq]
  decide

theorem same_shape_six (σ : Perm (Fin 6))
    (h : σ ∈ classSix {2,4} ∨ σ ∈ classSix {3,3}) :
    shape σ = (0,2) ∧ Cycles.count σ = 2 ∧ σ ∈ derangements (Fin 6) := by
  simp only [classSix, mem_filter, mem_univ, true_and] at h
  have hsum : σ.support.card = 6 := by
    rw [← sum_cycleType]
    rcases h with h|h <;> simp [h]
  have hh : heavies σ = 2 := by
    have he : Multiset.card σ.cycleType = heavies σ := by simp [cycleType, heavies_eq]
    rw [← he]
    rcases h with h|h <;> simp [h]
  have hs : singles σ = 0 := by rw [support_size] at hsum; omega
  refine ⟨Prod.ext hs hh, ?_, ?_⟩
  · change Fintype.card (Orbits σ) = 2
    rw [← orbit_card, hs, hh]
  · have hu : σ.support = univ := (card_eq_iff_eq_univ _).mp (by simpa using hsum)
    exact fun i => mem_support.mp (hu.symm ▸ mem_univ i)

theorem class_split :
    ((univ : Finset (Perm (Fin 6))).filter fun σ =>
      σ ∈ derangements (Fin 6) ∧ Cycles.count σ = 2) =
        classSix {2,4} ∪ classSix {3,3} := by
  symm
  apply eq_of_subset_of_card_le
  · intro σ h
    have he := same_shape_six σ (mem_union.mp h)
    exact mem_filter.mpr ⟨mem_univ _, he.2.2, he.2.1⟩
  · have hd : Disjoint (classSix {2,4}) (classSix {3,3}) := by
      refine disjoint_left.mpr fun σ h k => ?_
      have he : ({2,4} : Multiset ℕ) = {3,3} :=
        (mem_filter.mp h).2.symm.trans (mem_filter.mp k).2
      have h2 : 2 ∈ ({2,4} : Multiset ℕ) := by simp
      rw [he] at h2
      simp at h2
    rw [card_union_of_disjoint hd, ← Fintype.card_subtype]
    exact sizes_six.2.2.2.le

end
end Path103.Examples
