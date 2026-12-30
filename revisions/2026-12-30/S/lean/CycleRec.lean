import CycleCount

/-! The recurrence for permutations without fixed points, refined by orbit count. -/
namespace Path103.Cycles
open Equiv Equiv.Perm Fintype
open scoped Classical
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α]

theorem ins_derangement (a : α) (σ : Perm α) :
    ins a σ ∈ derangements (Option α) ↔ fixed σ ⊆ {a} := by
  constructor
  · intro h x hx
    have he := (mem_fixed σ x).mp hx
    by_contra hn
    have ha : x ≠ a := by simpa using hn
    exact h (some x) (by simp [ins_some, he, ha])
  · intro h y
    cases y with
    | none => simp
    | some x =>
      rw [ins_some]
      split
      · simp
      · rename_i he
        intro hx
        have e := Option.some.inj hx
        exact he (e.trans (Finset.mem_singleton.mp (h ((mem_fixed σ x).mpr e))))

theorem split_ins (a : α) (σ : Perm α) (b : ℕ) :
    (ins a σ ∈ derangements (Option α) ∧ count (ins a σ) = b) ↔
      (fixed σ = {a} ∧ count σ = b) ∨ (fixed σ = ∅ ∧ count σ = b) := by
  rw [count_ins, ins_derangement, Finset.subset_singleton_iff, or_and_right, or_comm]

theorem sum_ins (a : α) (b : ℕ) :
    (∑ σ : Perm α, if ins a σ ∈ derangements (Option α) ∧ count (ins a σ) = b+1
      then 1 else 0) = d (Fintype.card α - 1) b + d (Fintype.card α) (b+1) := by
  have h₁ := card_exact ({a} : Finset α) b
  have h₂ := card_exact (∅ : Finset α) (b+1)
  rw [Fintype.card_subtype, Finset.card_singleton, Finset.card_filter] at h₁
  rw [Fintype.card_subtype, Finset.card_empty, Nat.sub_zero, Nat.add_zero,
    Finset.card_filter] at h₂
  rw [← h₁, ← h₂, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [split_ins]
  have hn : ({a} : Finset α) ≠ ∅ := by simp
  split_ifs <;> grind

theorem D_option (b : ℕ) :
    D (Option α) (b+1) = Fintype.card α *
      (d (Fintype.card α - 1) b + d (Fintype.card α) (b+1)) := by
  unfold D
  rw [Fintype.card_subtype, Finset.card_filter, Finset.univ_perm_option,
    Finset.sum_map, Fintype.sum_prod_type, Fintype.sum_option]
  have h (σ : Perm α) :
      decomposeOption.symm (none, σ) ∉ derangements (Option α) := fun h ↦
    h none (by simp)
  simp only [Equiv.coe_toEmbedding, h, false_and, if_false, Finset.sum_const_zero, zero_add]
  exact (Finset.sum_const_nat (s := Finset.univ) (fun a _ ↦ sum_ins (α := α) a b)).trans
    (by rw [Finset.card_univ])

/-- Delete a distinguished element. A two-cycle leaves a new fixed point, whereas
deleting from a longer cycle leaves a derangement. -/
theorem d_rec (m b : ℕ) :
    d (m+2) (b+1) = (m+1) * (d m b + d (m+1) (b+1)) := by
  have h := D_option (α := Fin (m+1)) b
  rw [D_card, Fintype.card_option, Fintype.card_fin, Nat.add_sub_cancel] at h
  exact h

theorem d_zero_zero : d 0 0 = 1 := by
  let σ := (1 : Perm (Fin 0))
  have hs : σ ∈ derangements (Fin 0) := fun x ↦ Fin.elim0 x
  have hz : count σ = 0 := Nat.eq_zero_of_le_zero (by simpa using count_le σ)
  exact Fintype.card_ofSubsingleton ⟨σ, hs, hz⟩

theorem d_zero_succ (b : ℕ) : d 0 (b+1) = 0 := by
  unfold d D
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun ⟨σ, _, h⟩ ↦ ?_⟩
  have hl := count_le σ
  rw [h, Fintype.card_fin] at hl
  omega

theorem d_one (b : ℕ) : d 1 b = 0 := by
  unfold d D
  apply Fintype.card_eq_zero_iff.mpr
  exact ⟨fun ⟨σ, h, _⟩ ↦ h 0 (Subsingleton.elim _ _)⟩

theorem d_succ_zero (m : ℕ) : d (m+1) 0 = 0 := by
  unfold d D
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun ⟨σ, _, h⟩ ↦ ?_⟩
  exact (Fintype.card_eq_zero_iff.mp h).false (q σ 0)

theorem d_invalid (m b : ℕ) (h : m < 2*b) : d m b = 0 := by
  induction m using Nat.strong_induction_on generalizing b with
  | h m ih =>
    cases b with
    | zero => omega
    | succ b =>
      match m with
      | 0 => exact d_zero_succ b
      | 1 => exact d_one _
      | m+2 =>
        rw [d_rec, ih m (by omega) b (by omega), ih (m+1) (by omega) (b+1) (by omega)]
        simp

theorem d_bound (m b : ℕ) : d m b ≤ m.factorial := by
  unfold d D
  exact (Fintype.card_subtype_le _).trans (by simp [Fintype.card_perm])

end
end Path103.Cycles
#print axioms Path103.Cycles.d_rec
#print axioms Path103.Cycles.d_zero_zero
#print axioms Path103.Cycles.d_zero_succ
#print axioms Path103.Cycles.d_one
#print axioms Path103.Cycles.d_succ_zero
#print axioms Path103.Cycles.d_invalid
#print axioms Path103.Cycles.d_bound
