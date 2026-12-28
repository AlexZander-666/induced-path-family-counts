import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
For a fixed parent word count all assignments to matrix cells with prescribed
frequencies. Cells may have the same parent state. No arbitrary labelling
of the children is factored out.
-/

namespace Path103
open Equiv Finset
variable {I J A B : Type*}

/-- Restrict a compatible bijection to a fiber. -/
private def restrictMatch {p : I → B} {q : J → B} (e : I ≃ J)
    (he : ∀ i, q (e i) = p i) (b : B) :
    {i // p i = b} ≃ {j // q j = b} where
  toFun i := ⟨e i.val, (he i.val).trans i.property⟩
  invFun j := ⟨e.symm j.val, (he (e.symm j.val)).symm.trans
    ((congrArg q (e.apply_symm_apply j.val)).trans j.property)⟩
  left_inv i := Subtype.ext (e.symm_apply_apply i.val)
  right_inv j := Subtype.ext (e.apply_symm_apply j.val)

private def matchEquiv (p : I → B) (q : J → B) :
    {e : I ≃ J // ∀ i, q (e i) = p i} ≃
    (∀ b, {i // p i = b} ≃ {j // q j = b}) where
  toFun e := restrictMatch e.val e.property
  invFun t := ⟨ofFiberEquiv t, ofFiberEquiv_map t⟩
  left_inv e := Subtype.ext (Equiv.ext (fun _ ↦ rfl))
  right_inv t := by
    funext b
    refine Equiv.ext (fun ⟨i, hi⟩ ↦ ?_)
    subst b
    rfl

variable [Fintype I] [Fintype J] [Fintype B] [DecidableEq B]

/-- Size of one entry of a histogram. -/
def multiplicity (p : I → B) (b : B) : ℕ := Fintype.card {i // p i = b}

variable [DecidableEq I] [DecidableEq J]

/-- Count bijections of two indexed words preserving the specified color. -/
theorem count_matches (p : I → B) (q : J → B) (eq : ∀ b, multiplicity p b = multiplicity q b) :
    (univ.filter (fun e : I ≃ J ↦ ∀ i, q (e i) = p i)).card =
    ∏ b, (multiplicity p b).factorial := by
  rw [← Fintype.card_subtype, Fintype.card_congr (matchEquiv p q), Fintype.card_pi]
  exact prod_congr rfl fun b _ ↦ Fintype.card_equiv
    (Fintype.equivOfCardEq (α := {i // p i = b}) (β := {j // q j = b}) (eq b))

variable [Fintype A] [DecidableEq A]

omit [DecidableEq I] [DecidableEq J] [Fintype A] in
theorem precompose_hist (q : J → A) (e : I ≃ J) (a : A) :
    multiplicity (q ∘ e) a = multiplicity q a :=
  Fintype.card_congr (e.subtypeEquiv fun _ ↦ Iff.rfl)

/-- Slots I have prescribed parent colors p. The tokens J have cell names q.
The map δ sends a cell to its parent color. Only the token counts matter. -/
def placements (δ : A → B) (p : I → B) (q : J → A) : Finset (I → A) :=
  univ.filter fun r ↦ (∀ i, δ (r i) = p i) ∧ (∀ a, multiplicity r a = multiplicity q a)

private theorem one_placement (q : J → A) (r : I → A)
    (hr : ∀ a, multiplicity r a = multiplicity q a) :
    (univ.filter (fun e : I ≃ J ↦ q ∘ e = r)).card =
    ∏ a, (multiplicity q a).factorial := by
  exact (congrArg Finset.card (filter_congr (fun _ _ ↦ funext_iff))).trans
    ((count_matches r q hr).trans (prod_congr rfl fun a _ ↦ congrArg Nat.factorial (hr a)))

/-- Fixed-vector normalization. Use the type of legal pairs of child states
as A and take q to list each cell once for each of its matrix entries. -/
theorem pairing_factor (δ : A → B) (p : I → B) (q : J → A)
    (hp : ∀ b, multiplicity p b = multiplicity (δ ∘ q) b) :
    (placements δ p q).card * (∏ a, (multiplicity q a).factorial) =
    ∏ b, (multiplicity p b).factorial := by
  have counts := sum_card_fiberwise_eq_card_filter (univ : Finset (I ≃ J))
    (placements δ p q) (fun e ↦ q ∘ e)
  rw [sum_const_nat (fun r hr ↦ one_placement q r (mem_filter.mp hr).2.2)] at counts
  rw [counts, ← count_matches p (δ ∘ q) hp]
  exact congrArg Finset.card (filter_congr fun e _ ↦
    ⟨fun he ↦ (mem_filter.mp he).2.1,
     fun he ↦ mem_filter.mpr ⟨mem_univ _, he, precompose_hist q e⟩⟩)

omit [Fintype B] [DecidableEq B] in
/-- The all-labels factor for the root. The word q realizes the histogram. -/
theorem root_factor (q : I → A) :
    (univ.filter (fun r : I → A ↦ ∀ a, multiplicity r a = multiplicity q a)).card *
      (∏ a, (multiplicity q a).factorial) = (Fintype.card I).factorial := by
  have h := pairing_factor (fun _ : A ↦ ()) (fun _ : I ↦ ()) q (fun _ ↦ rfl)
  have hc : placements (fun _ : A ↦ ()) (fun _ : I ↦ ()) q =
      univ.filter (fun r : I → A ↦ ∀ a, multiplicity r a = multiplicity q a) :=
    filter_congr (fun _ _ ↦ ⟨And.right, fun hr ↦ ⟨fun _ ↦ rfl, hr⟩⟩)
  rw [← hc, h]
  simp [multiplicity]

end Path103

#print axioms Path103.pairing_factor
#print axioms Path103.root_factor
