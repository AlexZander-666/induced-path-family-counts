import CycleOrbit

/-! Counting permutations with a given set (or number) of fixed points and a given
number of cycles. The residual permutation is a derangement on the complement. -/
namespace Path103.Cycles
open Equiv Equiv.Perm Fintype
open scoped Classical
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

def D (A : Type) [Fintype A] [DecidableEq A] (b : ℕ) :=
  Fintype.card {σ : Perm A // σ ∈ derangements A ∧ count σ = b}

def d (n b : ℕ) := D (Fin n) b

theorem D_equiv (e : α ≃ β) (b : ℕ) : D α b = D β b := by
  apply Fintype.card_congr
  refine e.permCongr.subtypeEquiv ?_
  intro σ
  rw [count_congr]
  exact and_congr_left' (e.forall_congr (by intro x; simp))

theorem D_card (b : ℕ) : D α b = d (Fintype.card α) b :=
  D_equiv (Fintype.equivFin _) b

def fixed (σ : Perm α) := Finset.univ.filter (fun x ↦ σ x = x)

@[simp] theorem mem_fixed (σ : Perm α) (x : α) : x ∈ fixed σ ↔ σ x = x := by
  simp [fixed]

theorem fixed_card (σ : Perm α) : (fixed σ).card = Fintype.card {i // σ i = i} :=
  (Fintype.card_subtype _).symm

def fixedEquiv (S : Finset α) :
    derangements {x // x ∉ S} ≃ {σ : Perm α // fixed σ = S} :=
  (derangements.subtypeEquiv (fun x ↦ x ∉ S)).trans
    (subtypeEquivRight (fun σ ↦ by
      rw [Finset.ext_iff]
      exact forall_congr' fun x ↦ by simp [Function.IsFixedPt, iff_comm]))

theorem fixedEquiv_count (S : Finset α) (σ : derangements {x // x ∉ S}) :
    count (fixedEquiv S σ).val = count σ.val + S.card := by
  change count (ofSubtype σ.val) = _
  rw [count_subtype, Fintype.card_subtype]
  simp

theorem card_exact (S : Finset α) (b : ℕ) :
    Fintype.card {σ : Perm α // fixed σ = S ∧ count σ = b + S.card} =
      d (Fintype.card α - S.card) b := by
  have hs : Fintype.card {x // x ∉ S} = Fintype.card α - S.card := by
    rw [Fintype.card_subtype_compl]
    simp
  rw [← hs, ← D_card]
  symm
  apply Fintype.card_congr
  refine (subtypeSubtypeEquivSubtypeInter (· ∈ derangements {x // x ∉ S})
    (fun σ ↦ count σ = b)).symm.trans (Equiv.trans ?_
      (subtypeSubtypeEquivSubtypeInter (fun σ ↦ fixed σ = S)
        (fun σ ↦ count σ = b + S.card)))
  refine (fixedEquiv S).subtypeEquiv ?_
  intro σ
  simp only [fixedEquiv_count, Nat.add_right_cancel_iff]

/-- Choose the fixed points, then count derangements on the remaining names. -/
theorem card_class (a b : ℕ) :
    Fintype.card {σ : Perm α //
      Fintype.card {i // σ i = i} = a ∧ count σ = a + b} =
      (Fintype.card α).choose a * d (Fintype.card α - a) b := by
  let t := Finset.powersetCard a (Finset.univ : Finset α)
  let s := Finset.univ.filter (fun σ : Perm α ↦ count σ = a + b)
  have hf (S : Finset α) (hS : S ∈ t) :
      (s.filter (fun σ ↦ fixed σ = S)).card = d (Fintype.card α - a) b := by
    have hc := (Finset.mem_powersetCard.mp hS).2
    have he := card_exact S b
    rw [Fintype.card_subtype, hc, add_comm b a] at he
    rw [← he]
    congr 1
    ext σ
    simp [s, and_comm]
  rw [Fintype.card_subtype]
  calc
    _ = (s.filter (fun σ ↦ fixed σ ∈ t)).card := by
      congr 1
      ext σ
      simp [t, s, fixed_card, and_comm]
    _ = _ := by
      rw [← Finset.sum_card_fiberwise_eq_card_filter, Finset.sum_const_nat hf]
      simp [t]

/-- The signed class sum for the original k names. -/
theorem signed_class (k a b : ℕ) :
    (∑ σ : Perm (Fin k) with
      Fintype.card {i // σ i = i} = a ∧ count σ = a + b, (sign σ : ℤ)) =
      (k.choose a : ℤ) * (-1 : ℤ) ^ (k-a-b) * d (k-a) b := by
  have hf := card_class (α := Fin k) a b
  rw [Fintype.card_subtype, Fintype.card_fin] at hf
  rw [Finset.sum_congr (g := fun _ ↦ (-1 : ℤ) ^ (k-a-b)) rfl ?_,
      Finset.sum_const, hf, nsmul_eq_mul, Nat.cast_mul]
  · ring
  · intro σ h
    rw [sign_count, (Finset.mem_filter.mp h).2.2, Fintype.card_fin, Nat.sub_add_eq]
    simp

end
end Path103.Cycles
#print axioms Path103.Cycles.card_class
#print axioms Path103.Cycles.signed_class
