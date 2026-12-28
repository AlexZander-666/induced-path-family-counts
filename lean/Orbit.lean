import Graph
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Fintype.Sum

/-! Orbit compression for the signed count. The fixed tuples are in bijection with
all functions on cycle names, even when distinct cycles choose equal objects. -/
namespace Path103
open Equiv Equiv.Perm Finset
open scoped Classical
noncomputable section
variable {k : ℕ} (σ : Perm (Fin k))

abbrev Orbits := Quotient (SameCycle.setoid σ)
def orbitMap : Fin k → Orbits σ := Quotient.mk _

theorem orbit_onto : Function.Surjective (orbitMap σ) := Quotient.mk_surjective

theorem orbit_step (i : Fin k) : orbitMap σ (σ i) = orbitMap σ i :=
  Quotient.sound ((SameCycle.refl σ i).apply_left)

theorem descend {α : Type*} (f : Fin k → α) (h : ∀ i, f (σ i) = f i) :
    ∃ g : Orbits σ → α, g ∘ orbitMap σ = f := by
  have hpow (i : Fin k) (n : ℕ) : f ((σ ^ n) i) = f i := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Perm.mul_apply, h, ih]
  refine ⟨Quotient.lift f ?_, rfl⟩
  intro i j hij
  obtain ⟨n,rfl⟩ := SameCycle.exists_nat_pow_eq (show σ.SameCycle i j from hij)
  exact (hpow i n).symm

def short (x : Orbits σ) : Prop := sizes (orbitMap σ) x = 1
def singles := Fintype.card {x // short σ x}
def heavies := Fintype.card {x // ¬ short σ x}

abbrev Slots (a b : ℕ) := Fin a ⊕ Fin b
def slotWeight {a b : ℕ} : Slots a b → ℕ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 2)

def rename : Slots (singles σ) (heavies σ) ≃ Orbits σ :=
  (Equiv.sumCongr (Fintype.equivFin _).symm (Fintype.equivFin _).symm).trans (sumCompl (short σ))

theorem weight_rename (i : Slots (singles σ) (heavies σ)) :
    min 2 (sizes (orbitMap σ) (rename σ i)) = slotWeight i := by
  cases i with
  | inl i =>
    let x := (Fintype.equivFin {x // short σ x}).symm i
    change min 2 (sizes (orbitMap σ) x.val) = 1
    rw [show sizes (orbitMap σ) x.val = 1 from x.property]
    rfl
  | inr i =>
    let x := (Fintype.equivFin {x // ¬ short σ x}).symm i
    change min 2 (sizes (orbitMap σ) x.val) = 2
    have hn : sizes (orbitMap σ) x.val ≠ 1 := x.property
    obtain ⟨j,hj⟩ := orbit_onto σ x.val
    have hp : 0 < sizes (orbitMap σ) x.val :=
      card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    omega

theorem feasible : singles σ + 2 * heavies σ ≤ k := by
  have hsum : ∑ x, sizes (orbitMap σ) x = k := by
    unfold sizes
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  calc
    _ = ∑ i : Slots (singles σ) (heavies σ), slotWeight i := by
      simp [Fintype.sum_sum_type, slotWeight, mul_comm]
    _ ≤ ∑ i, sizes (orbitMap σ) (rename σ i) := by
      apply sum_le_sum
      intro i _
      rw [← weight_rename]
      exact min_le_right _ _
    _ = k := ((rename σ).sum_comp _).trans hsum

variable {α V : Type*} [Fintype V] [DecidableEq V] (inc : α → Finset V)

def expand (g : Slots (singles σ) (heavies σ) → α) :=
  (g ∘ (rename σ).symm) ∘ orbitMap σ

theorem expand_profile (g : Slots (singles σ) (heavies σ) → α) :
    namedProfile inc (expand σ g) = blockProfile inc slotWeight g := by
  unfold expand
  rw [compressed_profile]
  unfold blockProfile
  apply congrArg profile
  funext v
  rw [sum_filter, sum_filter]
  symm
  apply Fintype.sum_equiv (rename σ)
  intro i
  simp only [Function.comp_apply, Equiv.symm_apply_apply, weight_rename]

variable [Fintype α]

/-- The two sorts of forced blocks are labelled, with no restriction between blocks. -/
def forcedCount (a b u s : ℕ) : ℕ :=
  (univ.filter fun g : Slots a b → α ↦ blockProfile inc slotWeight g = (u,s)).card

theorem fixed_count (u s : ℕ) :
    forcedCount inc (singles σ) (heavies σ) u s =
      ((univ.filter (fun f : Fin k → α ↦ namedProfile inc f = (u,s))).filter
        (fun f ↦ ∀ i, f (σ i) = f i)).card := by
  refine card_bij (fun g _ ↦ expand σ g) ?_ ?_ ?_
  · intro g hg
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · rw [expand_profile]
      exact (mem_filter.mp hg).2
    · intro i
      simp only [expand, Function.comp_apply, orbit_step]
  · intro g _ g' _ he
    funext i
    obtain ⟨j,hj⟩ := orbit_onto σ (rename σ i)
    simpa only [expand, Function.comp_apply, hj, Equiv.symm_apply_apply] using congrFun he j
  · intro f hf
    obtain ⟨hf,hfix⟩ := mem_filter.mp hf
    obtain ⟨g,hg⟩ := descend σ f hfix
    have he : expand σ (g ∘ rename σ) = f := by
      rw [← hg]
      funext i
      simp [expand]
    refine ⟨g ∘ rename σ, mem_filter.mpr ⟨mem_univ _, ?_⟩, he⟩
    rw [← expand_profile, he]
    exact (mem_filter.mp hf).2

theorem one_orbit_sum (u s : ℕ) :
    (∑ f : Fin k → α with namedProfile inc f = (u,s), weight f σ) =
      (sign σ : ℤ) * forcedCount inc (singles σ) (heavies σ) u s := by
  rw [fixed_count, mul_comm, ← nsmul_eq_mul, ← sum_const]
  conv_rhs => rw [sum_filter]
  apply sum_congr rfl
  intro f _
  by_cases h : ∀ i, f (σ i) = f i <;> simp [weight, h]

def types (k : ℕ) : Finset (ℕ × ℕ) :=
  ((range (k+1)) ×ˢ (range (k+1))).filter fun z ↦ z.1 + 2 * z.2 ≤ k

def shape : ℕ × ℕ := (singles σ, heavies σ)

theorem in_types : shape σ ∈ types k := by
  have h := feasible σ
  simp only [types, shape, mem_filter, mem_product, mem_range]
  omega

def signedCoeff (k : ℕ) (z : ℕ × ℕ) : ℤ :=
  ∑ τ : Perm (Fin k) with shape τ = z, (sign τ : ℤ)

/-- Exact grouping, independently of the algorithm for computing signedCoeff. -/
theorem grouped (k u s : ℕ) :
    (∑ τ : Perm (Fin k), ∑ f : Fin k → α with namedProfile inc f = (u,s), weight f τ) =
      ∑ z ∈ types k, signedCoeff k z * forcedCount inc z.1 z.2 u s := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := types k)
    (g := shape) (fun i _ ↦ in_types i)]
  apply sum_congr rfl
  intro z _
  unfold signedCoeff
  rw [sum_mul]
  apply sum_congr rfl
  intro τ hτ
  rw [one_orbit_sum, ← (mem_filter.mp hτ).2]
  rfl

theorem graph_grouped (G : SimpleGraph V) (k u s : ℕ) :
    (∑ z ∈ types k, signedCoeff k z *
      forcedCount (fun p : PathSet G ↦ p.val) z.1 z.2 u s) =
      (k.factorial : ℤ) * unorderedCount G k u s := by
  rw [← grouped]
  exact graph_filter G k u s

end
end Path103
#print axioms Path103.graph_grouped
#print axioms Path103.fixed_count
