import CycleWork

/-! The absolute mass of the cycle coefficients. Bounds on arbitrary partial sums
are uniform in the order in which the distinct coefficient classes are processed. -/
namespace Path103.Cycles
open Equiv Equiv.Perm Finset
open scoped Classical
noncomputable section

variable {k : ℕ}

def key (σ : Perm (Fin k)) : ℕ × ℕ :=
  ((fixed σ).card, count σ - (fixed σ).card)

theorem fixed_le_count (σ : Perm (Fin k)) : (fixed σ).card ≤ count σ := by
  rw [fixed_card]
  refine Fintype.card_le_of_injective (fun i ↦ q σ i.val) ?_
  intro x y h
  have hs : σ.SameCycle x.val y.val := Quotient.exact h
  exact Subtype.ext (hs.eq_of_left x.property)

theorem key_iff (σ : Perm (Fin k)) (z : ℕ × ℕ) :
    key σ = z ↔ Fintype.card {i // σ i = i} = z.1 ∧ count σ = z.1 + z.2 := by
  have h := fixed_le_count σ
  rw [key, Prod.ext_iff, ← fixed_card]
  dsimp
  omega

theorem abs_fiber (k : ℕ) (z : ℕ × ℕ) :
    (evalCoeff k z.1 z.2).natAbs =
      (univ.filter (fun σ : Perm (Fin k) ↦ key σ = z)).card := by
  have h := card_class (α := Fin k) z.1 z.2
  rw [Fintype.card_subtype, Fintype.card_fin] at h
  simp only [evalCoeff_abs, key_iff, h]

theorem abs_mass (k : ℕ) (t : Finset (ℕ × ℕ)) :
    ∑ z ∈ t, (evalCoeff k z.1 z.2).natAbs =
      (univ.filter (fun σ : Perm (Fin k) ↦ key σ ∈ t)).card := by
  simp only [abs_fiber, sum_card_fiberwise_eq_card_filter]

theorem abs_mass_le (k : ℕ) (t : Finset (ℕ × ℕ)) :
    ∑ z ∈ t, (evalCoeff k z.1 z.2).natAbs ≤ k.factorial := by
  rw [abs_mass]
  exact (card_filter_le _ _).trans (by simp [Fintype.card_perm])

theorem key_valid (σ : Perm (Fin k)) : (key σ).1 + 2*(key σ).2 ≤ k := by
  have hpos : 0 < (evalCoeff k (key σ).1 (key σ).2).natAbs := by
    rw [abs_fiber]
    exact card_pos.mpr ⟨σ, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hs : (key σ).1 ≤ k := (fixed_le_count σ).trans (by simpa using count_le σ)
  by_contra hn
  rw [evalCoeff_abs, d_invalid _ _ (by omega), mul_zero] at hpos
  omega

theorem abs_mass_full (k : ℕ) :
    (∑ z ∈ ((range (k+1) ×ˢ range (k+1)).filter (fun z ↦ z.1 + 2*z.2 ≤ k)),
      (evalCoeff k z.1 z.2).natAbs) = k.factorial := by
  rw [abs_mass, filter_true_of_mem]
  · simp [Fintype.card_perm]
  · intro σ _
    have h := key_valid σ
    simp only [mem_filter, mem_product, mem_range]
    omega

theorem partial_bound (k M : ℕ) (t : Finset (ℕ × ℕ)) (T : ℕ × ℕ → ℕ)
    (h : ∀ z ∈ t, T z ≤ M) :
    (∑ z ∈ t, evalCoeff k z.1 z.2 * T z).natAbs ≤ k.factorial * M := by
  apply (Int.natAbs_sum_le _ _).trans
  apply le_trans _ (Nat.mul_le_mul_right M (abs_mass_le k t))
  rw [sum_mul]
  apply sum_le_sum
  intro z hz
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (h z hz)

theorem partial_bits (k n : ℕ) (t : Finset (ℕ × ℕ)) (T : ℕ × ℕ → ℕ)
    (h : ∀ z ∈ t, T z ≤ 2^(k*n)) :
    (∑ z ∈ t, evalCoeff k z.1 z.2 * T z).natAbs.size ≤ k.size*k + 1 + k*n := by
  apply (Nat.size_le_size (partial_bound k _ t T h)).trans
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_pos_right (Nat.size_le.mp (factorial_bits k))
    (Nat.pow_pos (by decide))

end
end Path103.Cycles
#print axioms Path103.Cycles.abs_mass_full
#print axioms Path103.Cycles.partial_bits
