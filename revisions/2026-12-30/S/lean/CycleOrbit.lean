import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Fintype.Sum

/-! Count all cycles using the quotient by SameCycle. Insertion just before a specified
point leaves the orbit set unchanged. Extending by fixed points adds singleton orbits. -/
namespace Path103.Cycles
open Equiv Equiv.Perm Fintype
open scoped Classical
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β]

abbrev Q (σ : Perm α) := Quotient (SameCycle.setoid σ)
def count (σ : Perm α) := Fintype.card (Q σ)

def q (σ : Perm α) : α → Q σ := Quotient.mk _

omit [Fintype α] in
theorem step (σ : Perm α) (x : α) : q σ (σ x) = q σ x :=
  Quotient.sound ((SameCycle.refl σ x).apply_left)

def lift (σ : Perm α) {γ : Type} (f : α → γ) (h : ∀ x, f (σ x) = f x) : Q σ → γ :=
  Quotient.lift f (by
    intro i j hij
    obtain ⟨n,rfl⟩ := SameCycle.exists_nat_pow_eq (show σ.SameCycle i j from hij)
    clear hij
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Perm.mul_apply, h, ih])

theorem count_congr (e : α ≃ β) (σ : Perm α) :
    count (e.permCongr σ) = count σ := by
  let τ := e.permCongr σ
  have h (x) : q τ (e (σ x)) = q τ (e x) := by
    simpa [τ] using step (e.permCongr σ) (e x)
  have k (y) : q σ (e.symm (τ y)) = q σ (e.symm y) := by simp [τ, step]
  exact Fintype.card_congr
    { toFun := lift τ (q σ ∘ e.symm) k
      invFun := lift σ (q τ ∘ e) h
      left_inv := by
        intro y
        induction y using Quotient.ind with
        | _ y => exact congrArg (q τ) (e.apply_symm_apply y)
      right_inv := by
        intro x
        induction x using Quotient.ind with
        | _ x => exact congrArg (q σ) (e.symm_apply_apply x) }

variable [DecidableEq α]

def ins (a : α) (σ : Perm α) : Perm (Option α) := decomposeOption.symm (some a, σ)

omit [Fintype α] in
@[simp] theorem ins_none (a : α) (σ : Perm α) : ins a σ none = some a := by simp [ins]

omit [Fintype α] in
theorem ins_some (a x : α) (σ : Perm α) :
    ins a σ (some x) = if σ x = a then none else some (σ x) := by
  by_cases h : σ x = a
  · simp [ins, h]
  · simp [ins, h, swap_apply_of_ne_of_ne]

theorem count_ins (a : α) (σ : Perm α) : count (ins a σ) = count σ := by
  let r : Option α → Q σ := (Option.elim · (q σ a) (q σ))
  have h₀ : q (ins a σ) (some a) = q (ins a σ) none := by
    simpa only [ins_none] using step (ins a σ) none
  have h (x) : q (ins a σ) (some (σ x)) = q (ins a σ) (some x) := by
    have k := step (ins a σ) (some x)
    rw [ins_some] at k
    split at k
    · rename_i he
      rw [he, h₀, k]
    · exact k
  have g (y) : r (ins a σ y) = r y := by
    cases y with
    | none => rw [ins_none]; rfl
    | some x =>
      rw [ins_some]
      split
      · rename_i he
        change q σ a = q σ x
        rw [← he, step]
      · exact step σ x
  exact Fintype.card_congr
    { toFun := lift (ins a σ) r g
      invFun := lift σ (q (ins a σ) ∘ some) h
      left_inv := by
        intro y
        induction y using Quotient.ind with
        | _ y =>
          cases y with
          | none => exact h₀
          | some x => rfl
      right_inv := by intro x; induction x using Quotient.ind; rfl }

omit [DecidableEq α] in
theorem count_option (σ : Perm α) : count σ.optionCongr = count σ + 1 := by
  let r : Option α → Option (Q σ) := Option.map (q σ)
  have g (y) : r (σ.optionCongr y) = r y := by cases y <;> simp [r, step]
  have h (x) : q σ.optionCongr (some (σ x)) = q σ.optionCongr (some x) := by
    simpa using step σ.optionCongr (some x)
  refine Eq.trans (Fintype.card_congr ?_) (Fintype.card_option (α := Q σ))
  exact
    { toFun := lift σ.optionCongr r g
      invFun := (Option.elim · (q σ.optionCongr none) (lift σ (q σ.optionCongr ∘ some) h))
      left_inv := by
        intro y
        induction y using Quotient.ind with
        | _ y => cases y <;> rfl
      right_inv := by
        intro x
        cases x with
        | none => rfl
        | some z => induction z using Quotient.ind; rfl }

omit [DecidableEq α] in
theorem count_subtype (p : α → Prop) [DecidablePred p] (σ : Perm (Subtype p)) :
    count (ofSubtype σ) = count σ + Fintype.card {x // ¬p x} := by
  let r : α → Q σ ⊕ {x // ¬p x} := fun x ↦
    if hx : p x then Sum.inl (q σ ⟨x,hx⟩) else Sum.inr ⟨x,hx⟩
  have g (y) : r (ofSubtype σ y) = r y := by
    by_cases hy : p y
    · rw [ofSubtype_apply_of_mem _ hy]
      simp [r, hy, (σ ⟨y,hy⟩).property, step]
    · rw [ofSubtype_apply_of_not_mem _ hy]
  have h (x : Subtype p) : q (ofSubtype σ) (σ x).val = q (ofSubtype σ) x.val := by
    simpa only [ofSubtype_apply_of_mem _ x.property] using step (ofSubtype σ) x.val
  refine Eq.trans (Fintype.card_congr ?_) (Fintype.card_sum (α := Q σ) (β := {x // ¬p x}))
  exact
    { toFun := lift (ofSubtype σ) r g
      invFun := Sum.elim (lift σ (q (ofSubtype σ) ∘ Subtype.val) h)
        (q (ofSubtype σ) ∘ Subtype.val)
      left_inv := by
        intro y
        induction y using Quotient.ind with
        | _ y =>
          change Sum.elim _ _ (r y) = _
          dsimp [r]
          split <;> rfl
      right_inv := by
        intro x
        cases x with
        | inl z =>
          induction z using Quotient.ind with
          | _ z =>
            change r z.val = _
            simp [r, z.property, q]
        | inr w =>
          change r w.val = _
          simp [r, w.property] }

omit [DecidableEq α] in
theorem count_le (σ : Perm α) : count σ ≤ Fintype.card α :=
  Fintype.card_le_of_surjective (q σ) Quotient.mk_surjective

theorem sign_count (σ : Perm α) : sign σ = (-1 : ℤˣ) ^ (Fintype.card α - count σ) := by
  refine Fintype.induction_empty_option
    (P := fun A [Fintype A] ↦ ∀ [DecidableEq A] (τ : Perm A),
      sign τ = (-1 : ℤˣ) ^ (Fintype.card A - count τ)) ?_ ?_ ?_ α σ
  · intro A B inst e ih dec τ
    let : Fintype A := Fintype.ofEquiv B e.symm
    obtain ⟨ρ, rfl⟩ := e.permCongr.surjective τ
    rw [sign_permCongr, count_congr, ← Fintype.card_congr e, ih]
  · intro dec τ
    rw [Subsingleton.elim τ 1, sign_one]
    simp
  · intro A inst ih
    let de : DecidableEq (Option A) := inferInstance
    intro dec τ
    have hd : dec = de := Subsingleton.elim _ _
    subst dec
    obtain ⟨⟨o,ρ⟩, rfl⟩ := decomposeOption.symm.surjective τ
    rw [Fintype.card_option]
    cases o with
    | none =>
      rw [decomposeOption_symm_sign, ih]
      simp [show Equiv.refl (Option A) = (1 : Perm (Option A)) from rfl, count_option]
    | some a =>
      change sign (ins a ρ) = (-1 : ℤˣ) ^ (Fintype.card A + 1 - count (ins a ρ))
      rw [count_ins, show Fintype.card A + 1 - count ρ = Fintype.card A - count ρ + 1 by
        have := count_le ρ
        omega]
      simp [ins, sign_mul, sign_swap', ih, pow_succ']

end
end Path103.Cycles
#print axioms Path103.Cycles.sign_count
#print axioms Path103.Cycles.count_subtype
