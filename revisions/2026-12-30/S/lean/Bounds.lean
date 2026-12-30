import Formula
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Bit bounds before cancellation, including arbitrary partial sums of (1). -/
namespace Path103
open Equiv Equiv.Perm Finset
open scoped Classical
noncomputable section

theorem total_mass (k : ℕ) :
    ∑ z ∈ types k, |coeff k z.1 z.2| = (k.factorial : ℤ) := by
  have h (z : ℕ × ℕ) : |coeff k z.1 z.2| =
      ∑ σ : Perm (Fin k) with shape σ = z, (1 : ℤ) := by
    rw [← coeff_eq, Prod.mk.eta, signedCoeff]
    have e : (∑ σ : Perm (Fin k) with shape σ = z, (sign σ : ℤ)) =
        ∑ σ : Perm (Fin k) with shape σ = z, (-1 : ℤ) ^ (k-z.1-z.2) := by
      apply sum_congr rfl
      intro σ hσ
      rw [shape_sign, ← (mem_filter.mp hσ).2]
      rfl
    rw [e, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, abs_mul, abs_pow]
    simp
  simp_rw [h]
  rw [sum_fiberwise_of_maps_to (g := shape) (fun i _ ↦ in_types i)]
  simp [Fintype.card_perm]

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem forced_bound (G : SimpleGraph V) (a b u s : ℕ) :
    forcedCount (fun p : PathSet G ↦ p.val) a b u s ≤
      2 ^ (Fintype.card V * (a+b)) := by
  have hp : Fintype.card (PathSet G) ≤ 2 ^ Fintype.card V := by
    rw [← Fintype.card_finset]
    exact Fintype.card_subtype_le _
  unfold forcedCount
  apply le_trans (card_le_univ _)
  rw [Fintype.card_fun, pow_mul]
  simpa [Slots] using Nat.pow_le_pow_left hp (a+b)

def partialNum (G : SimpleGraph V) (k u s : ℕ) (A : Finset (ℕ × ℕ)) : ℤ :=
  ∑ z ∈ A, coeff k z.1 z.2 * forcedCount (fun p : PathSet G ↦ p.val) z.1 z.2 u s

theorem before_cancel (G : SimpleGraph V) (k u s : ℕ) {A : Finset (ℕ × ℕ)}
    (hA : A ⊆ types k) :
    |partialNum G k u s A| ≤ (k.factorial : ℤ) * 2 ^ (Fintype.card V * k) := by
  unfold partialNum
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← total_mass, sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hA (fun z _ _ ↦ by positivity))
  apply sum_le_sum
  intro z hz
  rw [abs_mul, Nat.abs_cast]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hm : z.1 + 2 * z.2 ≤ k := (mem_filter.mp (hA hz)).2
  have h := (forced_bound G z.1 z.2 u s).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left (Fintype.card V)
      (show z.1 + z.2 ≤ k by omega)))
  exact_mod_cast h

theorem quadratic_bits (G : SimpleGraph V) (k u s : ℕ) {A : Finset (ℕ × ℕ)}
    (hk : k ≤ Fintype.card V) (hA : A ⊆ types k) :
    (partialNum G k u s A).natAbs < 2 ^ (2 * Fintype.card V ^ 2 + 1) := by
  let n := Fintype.card V
  have hf := (Nat.factorial_le_pow k).trans
    (Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self (n := k))) k)
  rw [← pow_mul] at hf
  have h := before_cancel G k u s hA
  rw [← Int.natCast_natAbs] at h
  have h' : (partialNum G k u s A).natAbs ≤ k.factorial * 2 ^ (n * k) := by
    exact_mod_cast h
  refine lt_of_le_of_lt (h'.trans (Nat.mul_le_mul_right _ hf)) ?_
  rw [← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  change k * k + n * k < 2 * n ^ 2 + 1
  have h1 := Nat.mul_le_mul hk hk
  have h2 := Nat.mul_le_mul_left n hk
  change k * k ≤ n * n at h1
  change n * k ≤ n * n at h2
  rw [sq]
  omega

end
end Path103
#print axioms Path103.total_mass
#print axioms Path103.quadratic_bits
