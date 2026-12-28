import Pairing
import Compression

/-! Labelled table recurrence for two independent classes, indexed by actual cell histograms. -/
namespace Path103.Tables
open Finset Equiv
open scoped Classical
noncomputable section

variable {h a b : ℕ} {A B Q X Y : Type*}

section Grouping
variable [Fintype A] [DecidableEq A] [DecidableEq B]

def compatible (δ : A → B) (p : Fin h → B) : Finset (Fin h → A) :=
  univ.filter fun r ↦ ∀ i, δ (r i) = p i

def matrices (δ : A → B) (p : Fin h → B) : Finset (A → ℕ) :=
  (compatible δ p).image multiplicity

def representative (δ : A → B) (p : Fin h → B) (M : ↥(matrices δ p)) : Fin h → A :=
  Classical.choose (mem_image.mp M.property)

theorem rep_spec (δ : A → B) (p : Fin h → B) (M : ↥(matrices δ p)) :
    representative δ p M ∈ compatible δ p ∧ multiplicity (representative δ p M) = M.val :=
  Classical.choose_spec (mem_image.mp M.property)

omit [Fintype A] in
theorem perm_of_hist {r q : Fin h → A} (eq : multiplicity r = multiplicity q) :
    ∃ e : Perm (Fin h), r = q ∘ e := by
  let f (c : A) : {i // r i = c} ≃ {i // q i = c} :=
    Fintype.equivOfCardEq (congrFun eq c)
  exact ⟨ofFiberEquiv f, funext fun i ↦ (ofFiberEquiv_map f i).symm⟩

def histFact (M : A → ℕ) : ℕ := ∏ c, (M c).factorial

variable [Fintype B]

theorem matrix_weight (δ : A → B) (p : Fin h → B) (M : ↥(matrices δ p)) :
    ((compatible δ p).filter (fun r ↦ multiplicity r = M.val)).card =
      histFact (multiplicity p) / histFact M.val := by
  let q := representative δ p M
  obtain ⟨hq, hm⟩ := rep_spec δ p M
  have hp : δ ∘ q = p := funext (mem_filter.mp hq).2
  have hc : (compatible δ p).filter (fun r ↦ multiplicity r = M.val) =
      placements δ p q := by
    rw [← hm, compatible, filter_filter]
    ext r
    simp only [placements, mem_filter, mem_univ, true_and, funext_iff]
    rfl
  have hf : (placements δ p q).card * histFact M.val = histFact (multiplicity p) := by
    rw [← hm]
    exact pairing_factor δ p q (by rw [hp]; exact fun _ ↦ rfl)
  have hn : 0 < histFact M.val :=
    Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun _ _ ↦ (Nat.factorial_pos _).ne')
  rw [hc, ← hf, Nat.mul_div_cancel _ hn]

theorem group_words (δ : A → B) (p : Fin h → B) (f : (Fin h → A) → ℕ)
    (hf : ∀ q (e : Perm (Fin h)), f (q ∘ e) = f q) :
    ∑ r ∈ compatible δ p, f r =
      ∑ M ∈ (matrices δ p).attach,
        (histFact (multiplicity p) / histFact M.val) * f (representative δ p M) := by
  have maps : ∀ r ∈ compatible δ p, multiplicity r ∈ matrices δ p :=
    fun r hr ↦ mem_image_of_mem _ hr
  rw [← sum_fiberwise_of_maps_to maps f, ← sum_attach]
  refine sum_congr rfl fun M _ ↦ ?_
  rw [← matrix_weight δ p M]
  apply sum_const_nat
  intro r hr
  obtain ⟨e, he⟩ := perm_of_hist ((mem_filter.mp hr).2.trans (rep_spec δ p M).2.symm)
  exact (congrArg f he).trans (hf _ e)

end Grouping

/-- The two classes have independent names, including when one or both are empty. -/
abbrev Slots (a b : ℕ) (X : Type*) := (Fin a → X) × (Fin b → X)
abbrev Grade := ℕ × ℕ

def mapSlots (f : X → Y) (x : Slots a b X) : Slots a b Y := (f ∘ x.1, f ∘ x.2)

def rename (e : Perm (Fin a)) (d : Perm (Fin b)) (x : Slots a b X) : Slots a b X :=
  (x.1 ∘ e, x.2 ∘ d)

def SymmetricScore (g : Slots a b X → Grade) : Prop :=
  ∀ x e d, g (rename e d x) = g x

def tally [Fintype X] [DecidableEq Q] (σ : X → Q) (g : Slots a b X → Grade)
    (p : Slots a b Q) (t : Grade) : ℕ :=
  (univ.filter fun x ↦ mapSlots σ x = p ∧ g x = t).card

def renEquiv (Z : Type*) (e : Perm (Fin a)) (d : Perm (Fin b)) : Perm (Slots a b Z) :=
  prodCongr (arrowCongr e.symm (Equiv.refl Z)) (arrowCongr d.symm (Equiv.refl Z))

section Count
variable [Fintype X] [DecidableEq Q]

theorem tally_rename (σ : X → Q) (g : Slots a b X → Grade) (hg : SymmetricScore g)
    (p : Slots a b Q) (t : Grade) (e : Perm (Fin a)) (d : Perm (Fin b)) :
    tally σ g (rename e d p) t = tally σ g p t := by
  unfold tally
  rw [card_filter, card_filter]
  symm
  refine Fintype.sum_equiv (renEquiv X e d) _ _ fun x ↦ ?_
  change (if mapSlots σ x = p ∧ g x = t then 1 else 0) =
    if renEquiv Q e d (mapSlots σ x) = renEquiv Q e d p ∧ g (rename e d x) = t then 1 else 0
  simp only [(renEquiv Q e d).injective.eq_iff, hg x e d]

theorem tally_hist (σ : X → Q) (g : Slots a b X → Grade) (hg : SymmetricScore g)
    (p q : Slots a b Q) (t : Grade) (ha : multiplicity p.1 = multiplicity q.1)
    (hb : multiplicity p.2 = multiplicity q.2) :
    tally σ g p t = tally σ g q t := by
  obtain ⟨e, he⟩ := perm_of_hist ha
  obtain ⟨d, hd⟩ := perm_of_hist hb
  have h : p = rename e d q := Prod.ext he hd
  rw [h, tally_rename σ g hg]

theorem tally_split (σ : X → Q) (g : Slots a b X → Grade)
    (D : Finset (Slots a b Q)) (t : Grade) :
    (univ.filter fun x ↦ mapSlots σ x ∈ D ∧ g x = t).card =
      ∑ p ∈ D, tally σ g p t := by
  have eq (p : Slots a b Q) :
      ((univ.filter fun x ↦ g x = t).filter fun x ↦ mapSlots σ x = p).card =
        tally σ g p t := by
    simp only [tally, filter_filter]
    exact congrArg Finset.card (filter_congr fun _ _ ↦ and_comm)
  simp_rw [← eq]
  rw [sum_card_fiberwise_eq_card_filter, filter_filter]
  exact congrArg Finset.card (filter_congr fun _ _ ↦ and_comm)
end Count

section Compressed
variable [Fintype X] [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B]

/-- Gather two classes separately. The projected state can also be a root acceptance bit. -/
theorem tally_compress (δ : Q → B) (σ : X → Q) (g : Slots a b X → Grade)
    (hg : SymmetricScore g) (p : Slots a b B) (t : Grade) :
    tally (δ ∘ σ) g p t =
      ∑ M ∈ (matrices δ p.1).attach, ∑ H ∈ (matrices δ p.2).attach,
        (histFact (multiplicity p.1) / histFact M.val) *
        (histFact (multiplicity p.2) / histFact H.val) *
        tally σ g (representative δ p.1 M, representative δ p.2 H) t := by
  let D := compatible δ p.1 ×ˢ compatible δ p.2
  have hc : tally (δ ∘ σ) g p t =
      (univ.filter fun x ↦ mapSlots σ x ∈ D ∧ g x = t).card := by
    apply congrArg Finset.card
    ext x
    simp only [mem_filter, mem_univ, true_and, D, mem_product, compatible, mapSlots,
      Prod.ext_iff, funext_iff, Function.comp_apply]
  rw [hc, tally_split, sum_product]
  have h₁ (r : Fin a → Q) (e : Perm (Fin a)) :
      ∑ s ∈ compatible δ p.2, tally σ g (r ∘ e, s) t =
        ∑ s ∈ compatible δ p.2, tally σ g (r, s) t :=
    sum_congr rfl fun s _ ↦ tally_rename σ g hg (r,s) t e (Equiv.refl _)
  rw [group_words δ p.1 (fun r ↦ ∑ s ∈ compatible δ p.2, tally σ g (r,s) t) h₁]
  refine sum_congr rfl fun M _ ↦ ?_
  let r := representative δ p.1 M
  have h₂ (s : Fin b → Q) (d : Perm (Fin b)) :
      tally σ g (r, s ∘ d) t = tally σ g (r, s) t :=
    tally_rename σ g hg (r,s) t (Equiv.refl _) d
  rw [group_words δ p.2 (fun s ↦ tally σ g (r,s) t) h₂, mul_sum]
  exact sum_congr rfl fun _ _ ↦ (Nat.mul_assoc _ _ _).symm

end Compressed

def splitSlots : Slots a b (X × Y) ≃ Slots a b X × Slots a b Y where
  toFun z := (mapSlots Prod.fst z, mapSlots Prod.snd z)
  invFun xy := (fun i ↦ (xy.1.1 i,xy.2.1 i), fun i ↦ (xy.1.2 i,xy.2.2 i))
  left_inv _ := rfl
  right_inv _ := rfl

def pairScore (g : Slots a b X → Grade) (h : Slots a b Y → Grade)
    (z : Slots a b (X × Y)) : Grade :=
  g (mapSlots Prod.fst z) + h (mapSlots Prod.snd z)

theorem pairScore_symm (g : Slots a b X → Grade) (h : Slots a b Y → Grade)
    (hg : SymmetricScore g) (hh : SymmetricScore h) : SymmetricScore (pairScore g h) :=
  fun z e d ↦ congrArg₂ (· + ·) (hg (mapSlots Prod.fst z) e d) (hh (mapSlots Prod.snd z) e d)

def splits (t : Grade) : Finset (Grade × Grade) :=
  let R := range (t.1 + 1) ×ˢ range (t.2 + 1)
  (R ×ˢ R).filter fun w ↦ w.1 + w.2 = t

theorem mem_splits (u v t : Grade) : (u,v) ∈ splits t ↔ u + v = t := by
  constructor
  · exact fun h ↦ (mem_filter.mp h).2
  · rintro rfl
    simp only [splits, mem_filter, mem_product, mem_range, Prod.fst_add, Prod.snd_add]
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, trivial⟩

section Product
variable [Fintype X] [Fintype Y] [DecidableEq A] [DecidableEq B]

/-- Split by the ordered pair of scores. Each grade fiber is a Cartesian product. -/
theorem tally_product (σ : X → A) (τ : Y → B) (g : Slots a b X → Grade)
    (h : Slots a b Y → Grade) (r : Slots a b (A × B)) (t : Grade) :
    tally (Prod.map σ τ) (pairScore g h) r t =
      ∑ w ∈ splits t, tally σ g (mapSlots Prod.fst r) w.1 *
        tally τ h (mapSlots Prod.snd r) w.2 := by
  let p := mapSlots Prod.fst r
  let q := mapSlots Prod.snd r
  let D : Finset (Slots a b X × Slots a b Y) :=
    univ.filter fun xy ↦ mapSlots σ xy.1 = p ∧ mapSlots τ xy.2 = q
  let f := fun xy : Slots a b X × Slots a b Y ↦ (g xy.1, h xy.2)
  have hc : tally (Prod.map σ τ) (pairScore g h) r t =
      (D.filter fun xy ↦ f xy ∈ splits t).card := by
    unfold tally D
    rw [filter_filter, card_filter, card_filter]
    refine Fintype.sum_equiv splitSlots _ _ fun z ↦ ?_
    have hz : mapSlots (Prod.map σ τ) z = r ↔
        (mapSlots σ (splitSlots z).1 = p ∧ mapSlots τ (splitSlots z).2 = q) :=
      splitSlots.injective.eq_iff.symm.trans Prod.ext_iff
    simp only [f, mem_splits, hz]
    rfl
  rw [hc, ← sum_card_fiberwise_eq_card_filter]
  refine sum_congr rfl fun w _ ↦ ?_
  unfold D tally
  rw [← card_product, filter_filter, ← filter_product]
  apply congrArg Finset.card
  ext xy
  simp only [f, mem_filter, mem_product, mem_univ, true_and, Prod.ext_iff, p, q]
  exact and_and_and_comm

end Product

/-- Matrix summation operator, with only the two marginal words passed to the two tables. -/
def mergeTable [Fintype Q] [DecidableEq Q] (δ : Q × Q → Q)
    (L R : Slots a b Q → Grade → ℕ) (p : Slots a b Q) (t : Grade) : ℕ :=
  ∑ M ∈ (matrices δ p.1).attach, ∑ H ∈ (matrices δ p.2).attach,
    (histFact (multiplicity p.1) / histFact M.val) *
    (histFact (multiplicity p.2) / histFact H.val) *
    ∑ w ∈ splits t,
      L (mapSlots Prod.fst (representative δ p.1 M, representative δ p.2 H)) w.1 *
      R (mapSlots Prod.snd (representative δ p.1 M, representative δ p.2 H)) w.2

/-- Equation (3), on arbitrary products. No positivity assumptions on label counts. -/
theorem mergeTable_correct [Fintype Q] [DecidableEq Q] [Fintype X] [Fintype Y]
    (δ : Q × Q → Q) (σ : X → Q) (τ : Y → Q)
    (g : Slots a b X → Grade) (h : Slots a b Y → Grade)
    (hg : SymmetricScore g) (hh : SymmetricScore h) :
    mergeTable δ (tally σ g) (tally τ h) =
      tally (δ ∘ Prod.map σ τ) (pairScore g h) := by
  funext p t
  rw [tally_compress δ _ _ (pairScore_symm g h hg hh)]
  simp only [mergeTable, tally_product]

end
end Path103.Tables

#print axioms Path103.Tables.matrix_weight
#print axioms Path103.Tables.tally_hist
#print axioms Path103.Tables.mergeTable_correct
