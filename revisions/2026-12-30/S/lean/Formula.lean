import OrbitSign
import CycleCount

/-! Equation (1) for the original graph, before implementing the two auxiliary tables. -/
namespace Path103
open Equiv Equiv.Perm Finset
open scoped Classical
noncomputable section

def coeff (k a b : ℕ) : ℤ :=
  (k.choose a : ℤ) * (-1 : ℤ) ^ (k-a-b) * Cycles.d (k-a) b

theorem coeff_eq (k a b : ℕ) : signedCoeff k (a,b) = coeff k a b := by
  unfold signedCoeff coeff
  rw [← Cycles.signed_class]
  apply sum_congr _ (fun _ _ ↦ rfl)
  apply filter_congr
  intro σ _
  change (singles σ, heavies σ) = (a,b) ↔
    Fintype.card {i // σ i = i} = a ∧ Fintype.card (Orbits σ) = a + b
  rw [← singles_eq, ← orbit_card, Prod.mk.injEq]
  omega

variable {V : Type*} [Fintype V] [DecidableEq V]

def numerator (k u s : ℕ) (T : ℕ → ℕ → ℕ → ℕ → ℕ) : ℤ :=
  ∑ z ∈ types k, coeff k z.1 z.2 * T z.1 z.2 u s

theorem formula (G : SimpleGraph V) (k u s : ℕ) :
    numerator k u s (forcedCount (fun p : PathSet G ↦ p.val)) =
      (k.factorial : ℤ) * unorderedCount G k u s := by
  rw [← graph_grouped]
  apply sum_congr rfl
  rintro ⟨a,b⟩ _
  rw [coeff_eq]

theorem extract_cell (G : SimpleGraph V) (k u s : ℕ) :
    (numerator k u s (forcedCount (fun p : PathSet G ↦ p.val)) /
      (k.factorial : ℤ)).toNat = unorderedCount G k u s := by
  rw [formula, Int.mul_ediv_cancel_left _ (by exact_mod_cast Nat.factorial_ne_zero k)]
  simp

end
end Path103
#print axioms Path103.formula
#print axioms Path103.extract_cell
