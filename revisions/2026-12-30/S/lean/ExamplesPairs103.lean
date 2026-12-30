import Families

/-! The two-label full-cover fibre is controlled by the intersection.
The second label type alone never creates a singly covered vertex. -/
namespace Path103.Examples
open Finset Geometry
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

abbrev T := forcedCount (fun p : PathSet G => p.val)

def pairSet (s : ℕ) : Finset (Finset V × Finset V) :=
  univ.filter fun p => IsInducedPathSet G p.1 ∧ IsInducedPathSet G p.2 ∧
    p.1 ∪ p.2 = univ ∧ (p.1 ∩ p.2).card + s = Fintype.card V

theorem two_profile (f : Slots 2 0 → PathSet G) :
    let A := (f (.inl 0)).val
    let B := (f (.inl 1)).val
    blockProfile Subtype.val slotWeight f =
      ((A ∪ B).card, ((A ∪ B) \ (A ∩ B)).card) := by
  intro A B
  unfold blockProfile profile
  simp only [sum_filter, Fintype.sum_sum_type, Fin.sum_univ_two, Fintype.sum_empty,
    add_zero, slotWeight, Sum.elim_inl]
  apply Prod.ext <;> apply congrArg Finset.card <;> ext v <;>
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_sdiff, mem_inter, A, B] <;>
    split_ifs <;> simp_all

theorem two_count (s : ℕ) :
    T G 2 0 (Fintype.card V) s = (pairSet G s).card := by
  have hm (f : Slots 2 0 → PathSet G) :
      blockProfile Subtype.val slotWeight f = (Fintype.card V,s) ↔
      ((f (.inl 0)).val,(f (.inl 1)).val) ∈ pairSet G s := by
    rw [two_profile, pairSet, mem_filter]
    simp only [Prod.mk.injEq, mem_univ, true_and, Subtype.property, card_eq_iff_eq_univ]
    apply and_congr_right
    intro h
    rw [h, card_sdiff_of_subset (subset_univ _), card_univ]
    have := card_le_univ ((f (.inl 0)).val ∩ (f (.inl 1)).val)
    omega
  unfold T forcedCount
  refine card_bij (fun f _ => ((f (.inl 0)).val, (f (.inl 1)).val))
    (fun f hf => (hm f).mp (mem_filter.mp hf).2) ?_ ?_
  · intro f _ g _ eq
    funext i
    rcases i with i|i
    · have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl|rfl
      · exact Subtype.ext (congrArg Prod.fst eq)
      · exact Subtype.ext (congrArg Prod.snd eq)
    · exact Fin.elim0 i
  · rintro ⟨A,B⟩ h
    obtain ⟨ha,hb,_⟩ := (mem_filter.mp h).2
    let f : Slots 2 0 → PathSet G :=
      Sum.elim (fun i => if i = 0 then ⟨A,ha⟩ else ⟨B,hb⟩) Fin.elim0
    exact ⟨f,mem_filter.mpr ⟨mem_univ _, (hm f).mpr h⟩,rfl⟩

theorem heavy_profile (f : Slots 0 1 → PathSet G) :
    blockProfile Subtype.val slotWeight f = ((f (.inr 0)).val.card,0) := by
  unfold blockProfile profile
  simp only [sum_filter, Fintype.sum_sum_type, Fintype.sum_empty, zero_add,
    Fin.sum_univ_one, slotWeight, Sum.elim_inr]
  have hp (p : Prop) [Decidable p] : (0 < if p then 2 else 0) ↔ p := by split <;> simp_all
  have hn (p : Prop) [Decidable p] : (if p then 2 else 0) ≠ 1 := by split <;> decide
  simp [hp, hn]

theorem heavy_zero (u s : ℕ) (hs : s ≠ 0) : T G 0 1 u s = 0 := by
  simp [T, forcedCount, heavy_profile, Ne.symm hs]

theorem heavy_full (h : IsInducedPathSet G univ) :
    T G 0 1 (Fintype.card V) 0 = 1 := by
  let f : Slots 0 1 → PathSet G := fun _ => ⟨univ,h⟩
  apply card_eq_one.mpr
  refine ⟨f, ?_⟩
  ext g
  simp only [mem_filter,mem_univ,true_and,heavy_profile,Prod.mk.injEq,and_true,
    card_eq_iff_eq_univ,mem_singleton]
  constructor
  · intro e
    funext i
    rcases i with i|i
    · exact Fin.elim0 i
    · rw [Subsingleton.elim i 0]
      exact Subtype.ext e
  · rintro rfl; rfl

theorem signed_two (u s : ℕ) :
    (2 : ℤ) * unorderedCount G 2 u s = (T G 2 0 u s : ℤ) - T G 0 1 u s := by
  have he := formula G 2 u s
  have htypes : types 2 = {(0,0),(0,1),(1,0),(2,0)} := by decide
  have cv : coeff 2 0 0 = 0 ∧ coeff 2 0 1 = -1 ∧ coeff 2 1 0 = 0 ∧ coeff 2 2 0 = 1 := by
    simp only [coeff, ← Cycles.evalD_eq]
    decide
  rw [numerator, htypes, sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton, cv.1, cv.2.1, cv.2.2.1, cv.2.2.2,
    show Nat.factorial 2 = 2 by decide, Nat.cast_ofNat] at he
  unfold T
  simp only [zero_mul, one_mul, neg_mul, zero_add] at he
  omega

end
end Path103.Examples
