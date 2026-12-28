import Orbit
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! The long orbits correspond bijectively to the nontrivial cycle factors.
Hence a shape has a well-defined sign. -/
namespace Path103
open Equiv Equiv.Perm Finset
open scoped Classical
noncomputable section
variable {k : ℕ} (σ : Perm (Fin k))

theorem orbit_card : singles σ + heavies σ = Fintype.card (Orbits σ) := by
  simpa [Slots] using Fintype.card_congr (rename σ)

theorem short_iff (i : Fin k) : short σ (orbitMap σ i) ↔ σ i = i := by
  unfold short sizes
  rw [card_eq_one]
  constructor
  · rintro ⟨j,h⟩
    have hh (t : Fin k) (ht : orbitMap σ t = orbitMap σ i) : t = j :=
      mem_singleton.mp (h ▸ (show t ∈ univ.filter (fun x ↦ orbitMap σ x = orbitMap σ i)
        from mem_filter.mpr ⟨mem_univ _, ht⟩))
    exact (hh _ (orbit_step σ i)).trans (hh i rfl).symm
  · intro hi
    refine ⟨i, ext fun j ↦ ?_⟩
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h ↦ (show σ.SameCycle i j from Quotient.exact h.symm).eq_of_left hi |>.symm,
      fun h ↦ congrArg _ h⟩

theorem singles_eq : singles σ = Fintype.card {i // σ i = i} := by
  unfold singles
  rw [Fintype.card_subtype, Fintype.card_subtype]
  symm
  refine card_bij (fun i _ ↦ orbitMap σ i) ?_ ?_ ?_
  · exact fun i hi ↦ mem_filter.mpr ⟨mem_univ _,(short_iff σ i).mpr (mem_filter.mp hi).2⟩
  · exact fun _ h _ _ he ↦ (show σ.SameCycle _ _ from Quotient.exact he).eq_of_left
      (mem_filter.mp h).2
  · intro x hx
    obtain ⟨i,rfl⟩ := orbit_onto σ x
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,(short_iff σ i).mp (mem_filter.mp hx).2⟩,rfl⟩

theorem support_size : σ.support.card = k - singles σ := by
  have h := card_filter_add_card_filter_not (s := univ) (fun i ↦ σ i = i)
  have e : (univ.filter fun i ↦ ¬ σ i = i) = σ.support := by ext; simp
  rw [e, card_univ, Fintype.card_fin] at h
  rw [singles_eq, Fintype.card_subtype]
  omega

def factorOf : Orbits σ → Perm (Fin k) :=
  Quotient.lift σ.cycleOf (fun _ _ h ↦ SameCycle.cycleOf_eq h)

theorem heavies_eq : heavies σ = σ.cycleFactorsFinset.card := by
  unfold heavies
  rw [Fintype.card_subtype]
  refine card_bij (fun x _ ↦ factorOf σ x) ?_ ?_ ?_
  · intro x hx
    obtain ⟨i,rfl⟩ := orbit_onto σ x
    exact cycleOf_mem_cycleFactorsFinset_iff.mpr
      (mem_support.mpr (mt (short_iff σ i).mpr (mem_filter.mp hx).2))
  · intro x hx y hy he
    obtain ⟨i,rfl⟩ := orbit_onto σ x
    obtain ⟨j,rfl⟩ := orbit_onto σ y
    have hi := mem_support.mpr (mt (short_iff σ i).mpr (mem_filter.mp hx).2)
    have hj := mem_support.mpr (mt (short_iff σ j).mpr (mem_filter.mp hy).2)
    exact Quotient.sound ((sameCycle_iff_cycleOf_eq_of_mem_support hi hj).mpr he)
  · intro c hc
    obtain ⟨i,hi,_⟩ := (mem_cycleFactorsFinset_iff.mp hc).1
    have hm : i ∈ c.support := mem_support.mpr hi
    have ht := mem_cycleFactorsFinset_support_le hc hm
    exact ⟨orbitMap σ i,mem_filter.mpr ⟨mem_univ _,
      mt (short_iff σ i).mp (mem_support.mp ht)⟩,(cycle_is_cycleOf hm hc).symm⟩

theorem shape_sign :
    (sign σ : ℤ) = (-1 : ℤ) ^ (k - singles σ - heavies σ) := by
  have he : Multiset.card σ.cycleType = heavies σ := by simp [cycleType,heavies_eq]
  rw [sign_of_cycleType, sum_cycleType, support_size, he, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one]
  have hf := feasible σ
  rw [show k - singles σ + heavies σ =
    k - singles σ - heavies σ + 2 * heavies σ by omega, pow_add, pow_mul]
  simp

end
end Path103
#print axioms Path103.shape_sign
