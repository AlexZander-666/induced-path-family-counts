import Distinct

/-! Why multiplicity may be truncated at two *inside* a forced cell. -/
namespace Path103

open Finset

variable {B α V : Type*} [Fintype B] [DecidableEq B] [Fintype V] [DecidableEq V]

omit [Fintype B] in
theorem cap_sum (A : Finset B) (w : B → ℕ) :
    min 2 (∑ b ∈ A, w b) = min 2 (∑ b ∈ A, min 2 (w b)) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert b A h ih =>
    rw [sum_insert h, sum_insert h]
    omega

omit [DecidableEq V] in
theorem profile_of_cap {x y : V → ℕ} (h : ∀ v, min 2 (x v) = min 2 (y v)) :
    profile x = profile y := by
  have hh (v : V) : (0 < x v ↔ 0 < y v) ∧ (x v = 1 ↔ y v = 1) := by
    specialize h v
    omega
  exact congrArg₂ Prod.mk
    (congrArg Finset.card (filter_congr (fun v _ ↦ (hh v).1)))
    (congrArg Finset.card (filter_congr (fun v _ ↦ (hh v).2)))

/-- A weighted block assignment; g need not be injective. -/
noncomputable def blockProfile (inc : α → Finset V) (w : B → ℕ) (g : B → α) : ℕ × ℕ :=
  profile (fun v ↦ ∑ b : B with v ∈ inc (g b), w b)

theorem cap_blocks (inc : α → Finset V) (w : B → ℕ) (g : B → α) :
    blockProfile inc w g = blockProfile inc (fun b ↦ min 2 (w b)) g := by
  apply profile_of_cap
  exact fun _ ↦ cap_sum _ w

/-- Fiber sizes are the actual block lengths. -/
def sizes {k : ℕ} (π : Fin k → B) (b : B) : ℕ :=
  (univ.filter (fun i ↦ π i = b)).card

theorem expanded_profile (inc : α → Finset V) {k : ℕ} (π : Fin k → B) (g : B → α) :
    namedProfile inc (g ∘ π) = blockProfile inc (sizes π) g := by
  simp [namedProfile, blockProfile, sizes, sum_card_fiberwise_eq_card_filter]

/-- No decisions about equality between distinct blocks are made here. -/
theorem compressed_profile (inc : α → Finset V) {k : ℕ} (π : Fin k → B) (g : B → α) :
    namedProfile inc (g ∘ π) = blockProfile inc (fun b ↦ min 2 (sizes π b)) g :=
  (expanded_profile inc π g).trans (cap_blocks inc (sizes π) g)

/-- After matching block names, preserving singleton versus heavy suffices. -/
theorem same_kind (inc : α → Finset V) {k k' : ℕ} (π : Fin k → B) (ρ : Fin k' → B)
    (g : B → α) (h : ∀ b, min 2 (sizes π b) = min 2 (sizes ρ b)) :
    namedProfile inc (g ∘ π) = namedProfile inc (g ∘ ρ) :=
  (compressed_profile inc π g).trans
    ((congrArg (fun w ↦ blockProfile inc w g) (funext h)).trans
      (compressed_profile inc ρ g).symm)

end Path103

#print axioms Path103.compressed_profile
#print axioms Path103.same_kind
