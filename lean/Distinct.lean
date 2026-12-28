import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

/-!
The signed test is on the full tuple. A predicate on that tuple can see
multiplicities before cancellation. Only on injections do we pass to the image.
-/
namespace Path103

open Equiv Equiv.Perm Finset
open scoped Classical

variable {I α : Type*} [Fintype I] [DecidableEq I]

/-- The weight of one permutation for the assignment of objects to slots. -/
noncomputable def weight (f : I → α) (σ : Perm I) : ℤ :=
  if (∀ i, f (σ i) = f i) then (sign σ : ℤ) else 0

omit [Fintype I] in
private theorem swap_same (f : I → α) {x y : I} (h : f x = f y) (i : I) :
    f (swap x y i) = f i := by
  grind

private theorem flip_weight (f : I → α) {x y : I} (h : f x = f y) (hne : x ≠ y)
    (σ : Perm I) : weight f (swap x y * σ) = -weight f σ := by
  simp [weight, Perm.mul_apply, swap_same f h, sign_swap hne, apply_ite Neg.neg]

private theorem cancel_duplicate (f : I → α) {x y : I} (h : f x = f y) (hne : x ≠ y) :
    (∑ σ : Perm I, weight f σ) = 0 := by
  have hflip := Fintype.sum_equiv (Equiv.mulLeft (swap x y))
    (fun σ ↦ -weight f σ) (weight f) (fun σ ↦ (flip_weight f h hne σ).symm)
  rw [Finset.sum_neg_distrib] at hflip
  omega

private theorem keep_injection (f : I → α) (hf : Function.Injective f) :
    (∑ σ : Perm I, weight f σ) = 1 := by
  have hfix (σ : Perm I) : (∀ i, f (σ i) = f i) ↔ σ = 1 :=
    ⟨fun h ↦ Equiv.ext (fun i ↦ hf (h i)), fun e ↦ e.symm ▸ fun _ ↦ rfl⟩
  simp [weight, hfix]

/-- The filter works pointwise, even for an empty type of slots. -/
theorem signed_filter (f : I → α) :
    (∑ σ : Perm I, weight f σ) = if Function.Injective f then (1 : ℤ) else 0 :=
  if hf : Function.Injective f then
    (keep_injection f hf).trans (if_pos hf).symm
  else
    let ⟨_, _, h, hne⟩ := Function.not_injective_iff.mp hf
    (cancel_duplicate f h hne).trans (if_neg hf).symm

/-- Restrict to an arbitrary collection before summing, preserving joint statistics. -/
theorem filter_cell (C : Finset (I → α)) :
    (∑ σ : Perm I, ∑ f ∈ C, weight f σ) =
      ((C.filter Function.Injective).card : ℤ) := by
  rw [Finset.sum_comm]
  simp [signed_filter]

variable [DecidableEq α] {k : ℕ}

private theorem image_order (T : Finset α) (e : Fin k ≃ T) :
    univ.image (fun i ↦ (e i).val) = T :=
  Finset.ext fun x ↦
    ⟨fun hx ↦
       let ⟨i, _, hi⟩ := mem_image.mp hx
       hi ▸ (e i).property,
     fun hx ↦
       let ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
       mem_image.mpr ⟨i, mem_univ i, congrArg Subtype.val hi⟩⟩

private noncomputable def orderOfImage (T : Finset α) (f : Fin k → α)
    (hinj : Function.Injective f) (him : univ.image f = T) : Fin k ≃ T :=
  Equiv.ofBijective (fun i ↦ ⟨f i, him ▸ mem_image_of_mem f (mem_univ i)⟩)
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun x ↦
      let ⟨i, _, hi⟩ := mem_image.mp (show x.val ∈ univ.image f from him.symm ▸ x.property)
      ⟨i, Subtype.ext hi⟩⟩

variable [Fintype α]

/-- Each k-set has exactly k! injective enumerations. -/
theorem image_fiber (T : Finset α) (hT : T.card = k) :
    (((univ : Finset (Fin k → α)).filter Function.Injective).filter
      (fun f ↦ univ.image f = T)).card = k.factorial := by
  have hsize : Fintype.card (Fin k ≃ T) = k.factorial :=
    (Fintype.card_equiv
      (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans hT)).symm).trans
      (congrArg Nat.factorial (Fintype.card_fin k))
  refine Eq.trans (b := (univ : Finset (Fin k ≃ T)).card) ?_ (card_univ.trans hsize)
  exact Eq.symm (Finset.card_bij (fun (e : Fin k ≃ T) _ ↦ fun i ↦ (e i).val)
    (fun e _ ↦ mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, Subtype.val_injective.comp e.injective⟩, image_order T e⟩)
    (fun _ _ _ _ he ↦ Equiv.ext (fun i ↦ Subtype.ext (congrFun he i)))
    (fun f hf ↦
      let ⟨h, him⟩ := mem_filter.mp hf
      ⟨orderOfImage T f (mem_filter.mp h).2 him, mem_univ _, rfl⟩))

/-- A joint cell may use any multiplicity-sensitive test. Only its restriction
to injective tuples has to agree with membership of the corresponding k-set. -/
theorem unordered_cell (C : Finset (Fin k → α)) (families : Finset (Finset α))
    (size : ∀ T ∈ families, T.card = k)
    (compat : ∀ f : Fin k → α, Function.Injective f →
      (f ∈ C ↔ univ.image f ∈ families)) :
    (∑ σ : Perm (Fin k), ∑ f ∈ C, weight f σ) =
      (k.factorial : ℤ) * families.card := by
  have same : C.filter Function.Injective =
      ((univ : Finset (Fin k → α)).filter Function.Injective).filter
        (fun f ↦ univ.image f ∈ families) :=
    Finset.ext fun f ↦
      ⟨fun hm ↦
        let ⟨hc, hi⟩ := mem_filter.mp hm
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hi⟩, (compat f hi).mp hc⟩,
       fun hm ↦
        let ⟨hm', ht⟩ := mem_filter.mp hm
        let hi := (mem_filter.mp hm').2
        mem_filter.mpr ⟨(compat f hi).mpr ht, hi⟩⟩
  rw [filter_cell, filter_congr_decidable C Function.Injective _, same,
    ← sum_card_fiberwise_eq_card_filter _ families
    (fun f : Fin k → α ↦ univ.image f), sum_const_nat (fun T h ↦ image_fiber T (size T h)),
    Nat.cast_mul, mul_comm]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Numbers of vertices covered at least once and exactly once. -/
noncomputable def profile (c : V → ℕ) : ℕ × ℕ :=
  ((univ.filter (fun v ↦ 0 < c v)).card, (univ.filter (fun v ↦ c v = 1)).card)

/-- Each slot makes a contribution. In particular equal entries are not merged. -/
noncomputable def namedProfile (inc : α → Finset V) (f : Fin k → α) : ℕ × ℕ :=
  profile (fun v ↦ (univ.filter (fun i ↦ v ∈ inc (f i))).card)

/-- Each different member of a set makes one contribution. -/
noncomputable def setProfile (inc : α → Finset V) (T : Finset α) : ℕ × ℕ :=
  profile (fun v ↦ (T.filter (fun a ↦ v ∈ inc a)).card)

omit [Fintype α] in
theorem profile_image (inc : α → Finset V) (f : Fin k → α) (hf : Function.Injective f) :
    setProfile inc (univ.image f) = namedProfile inc f := by
  simp [setProfile, namedProfile, filter_image, card_image_of_injective _ hf]

/-- For any finite path type (membership map inc), any k, and any joint cell,
the signed fixed-tuples sum is k! times the exact unordered answer. -/
theorem joint_cell (inc : α → Finset V) (k u s : ℕ) :
    (∑ σ : Perm (Fin k),
       ∑ f : Fin k → α with namedProfile inc f = (u,s), weight f σ) =
      (k.factorial : ℤ) *
        ((univ.filter (fun T : Finset α ↦ T.card = k ∧ setProfile inc T = (u,s))).card : ℤ) := by
  refine unordered_cell _ _ (fun _ ht ↦ (mem_filter.mp ht).2.1) ?_
  intro f hf
  simp [profile_image inc f hf, card_image_of_injective _ hf]

end Path103

#print axioms Path103.signed_filter
#print axioms Path103.unordered_cell
#print axioms Path103.joint_cell
