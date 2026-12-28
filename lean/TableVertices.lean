import TableBridge
import Mathlib.Data.Finset.Sum

/-! The labelled dynamic program on disjoint vertex sums, with singleton leaves. -/
namespace Path103.Tables
open Finset Equiv
open scoped Classical
noncomputable section

variable {a b : ℕ} {V W Q : Type*}

def weight {a b : ℕ} : Fin a ⊕ Fin b → ℕ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 2)

section Score
variable [Fintype V] [DecidableEq V]

def score (x : Slots a b (Finset V)) : Grade :=
  blockProfile id weight (Sum.elim x.1 x.2)

def rootCount (a b : ℕ) (ok : Finset V → Bool) (t : Grade) : ℕ :=
  (univ.filter fun x : Slots a b (Finset V) ↦
    (∀ i, ok (x.1 i) = true) ∧ (∀ j, ok (x.2 j) = true) ∧ score x = t).card

omit [Fintype V] in
def hits (x : Slots a b (Finset V)) (v : V) : ℕ :=
  ∑ i : Fin a ⊕ Fin b with v ∈ Sum.elim x.1 x.2 i, weight i

omit [Fintype V] in
theorem hits_formula (x : Slots a b (Finset V)) (v : V) :
    hits x v = (univ.filter fun i ↦ v ∈ x.1 i).card +
      (univ.filter fun i ↦ v ∈ x.2 i).card * 2 := by
  simp only [hits, sum_filter, Fintype.sum_sum_type, weight, Sum.elim_inl, Sum.elim_inr,
    card_filter, sum_mul, ite_mul, one_mul, zero_mul]
  rfl

theorem score_symm : SymmetricScore (score (V := V) (a := a) (b := b)) := by
  intro x e d
  change profile (hits (rename e d x)) = profile (hits x)
  apply congrArg profile
  funext v
  rw [hits_formula, hits_formula]
  have aux {m : ℕ} (r : Fin m → Finset V) (f : Perm (Fin m)) :
      (univ.filter fun i ↦ v ∈ r (f i)).card = (univ.filter fun i ↦ v ∈ r i).card := by
    rw [card_filter, card_filter]
    exact Fintype.sum_equiv f _ _ fun _ ↦ rfl
  exact congrArg₂ (· + ·) (aux x.1 e) (congrArg (· * 2) (aux x.2 d))

variable [Fintype W] [DecidableEq W]

theorem score_sum (x : Slots a b (Finset (V ⊕ W))) :
    score x = pairScore score score (mapSlots Finset.sumEquiv x) := by
  let l := mapSlots Finset.toLeft x
  let r := mapSlots Finset.toRight x
  have hl (v : V) : hits x (Sum.inl v) = hits l v := by
    simp [hits_formula, l, mapSlots]
  have hr (w : W) : hits x (Sum.inr w) = hits r w := by
    simp [hits_formula, r, mapSlots]
  change profile (hits x) = profile (hits l) + profile (hits r)
  simp only [profile, card_filter, Fintype.sum_sum_type, hl, hr]
  rfl
end Score

section Program
variable [Fintype Q] [DecidableEq Q]

def allTrue (h : ℕ) : Fin h → Bool := fun _ ↦ true

theorem hist_true (h : ℕ) : histFact (multiplicity (allTrue h)) = h.factorial := by
  simp [histFact, multiplicity, allTrue, Fintype.card_subtype]

/-- Equation (4) as an operator on the fixed-word table. -/
def acceptTable (ok : Q → Bool) (T : Slots a b Q → Grade → ℕ) (t : Grade) : ℕ :=
  ∑ M ∈ (matrices ok (allTrue a)).attach,
    ∑ H ∈ (matrices ok (allTrue b)).attach,
      (a.factorial / histFact M.val) * (b.factorial / histFact H.val) *
      T (representative ok (allTrue a) M, representative ok (allTrue b) H) t

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem acceptTable_correct (ok : Q → Bool) (σ : Finset V → Q) (t : Grade) :
    acceptTable ok (tally σ (score (a := a) (b := b))) t =
      rootCount a b (ok ∘ σ) t := by
  have h : rootCount a b (ok ∘ σ) t =
      tally (ok ∘ σ) score (allTrue a, allTrue b) t := by
    apply congrArg Finset.card
    ext x
    simp only [mem_filter, mem_univ, true_and, mapSlots, Prod.mk.injEq, funext_iff,
      Function.comp_apply, allTrue, and_assoc]
  rw [h, tally_compress ok σ score score_symm]
  simp only [acceptTable, hist_true]

/-- Restriction to the disjoint halves is bijective on each labelled assignment. -/
theorem merge_vertex (δ : Q × Q → Q) (σ : Finset V → Q) (τ : Finset W → Q) :
    mergeTable δ (tally σ (score (a := a) (b := b))) (tally τ score) =
      tally (fun Z : Finset (V ⊕ W) ↦ δ (σ Z.toLeft, τ Z.toRight)) score := by
  rw [mergeTable_correct _ _ _ _ _ score_symm score_symm]
  funext p t
  unfold tally
  rw [card_filter, card_filter]
  symm
  let e : Finset (V ⊕ W) ≃ Finset V × Finset W := Finset.sumEquiv.toEquiv
  let f := prodCongr (arrowCongr (Equiv.refl (Fin a)) e)
    (arrowCongr (Equiv.refl (Fin b)) e)
  refine Fintype.sum_equiv f _ _ fun x ↦ ?_
  rw [score_sum]
  rfl

end Program

section Leaf
variable [DecidableEq Q]

def leafState (empty single : Q) (X : Finset Unit) : Q :=
  if () ∈ X then single else empty

def decode (single : Q) (q : Q) : Finset Unit :=
  if q = single then univ else ∅

theorem decode_leaf (empty single : Q) (ne : empty ≠ single) (X : Finset Unit) :
    decode single (leafState empty single X) = X := by
  ext u
  cases u
  by_cases hx : () ∈ X <;> simp [decode, leafState, hx, ne]

theorem decode_word (empty single : Q) (ne : empty ≠ single)
    (x : Slots a b (Finset Unit)) :
    mapSlots (decode single) (mapSlots (leafState empty single) x) = x := by
  simp only [mapSlots, Function.comp_def, decode_leaf empty single ne]

theorem leaf_decode (empty single : Q) (q : Q) :
    leafState empty single (decode single q) = q ↔ q = empty ∨ q = single := by
  by_cases hs : q = single
  · simp [hs, leafState, decode]
  · simp [leafState, decode, hs, eq_comm]

def leafGrade (single : Q) (p : Slots a b Q) : Grade :=
  let n := multiplicity p.1 single + multiplicity p.2 single * 2
  (if 0 < n then 1 else 0, if n = 1 then 1 else 0)

theorem leaf_grade (single : Q) (p : Slots a b Q) :
    score (mapSlots (decode single) p) = leafGrade single p := by
  change profile (hits (mapSlots (decode single) p)) = leafGrade single p
  have dec (q : Q) : () ∈ decode single q ↔ q = single := by
    by_cases h : q = single <;> simp [decode, h]
  simp [profile, hits_formula, mapSlots, dec, leafGrade, multiplicity, Fintype.card_subtype,
    card_filter, -sum_boole]
  constructor <;> split <;> simp_all only [card_singleton, card_empty]

def leafTable (empty single : Q) (p : Slots a b Q) (t : Grade) : ℕ :=
  if ((∀ i, p.1 i = empty ∨ p.1 i = single) ∧
      (∀ j, p.2 j = empty ∨ p.2 j = single)) ∧ leafGrade single p = t then 1 else 0

theorem leaf_correct (empty single : Q) (ne : empty ≠ single) :
    leafTable (a := a) (b := b) empty single =
      tally (leafState empty single) score := by
  funext p t
  unfold tally
  rw [card_filter, sum_eq_single_of_mem (mapSlots (decode single) p) (mem_univ _)]
  · rw [leaf_grade]
    simp only [leafTable, mapSlots, Prod.ext_iff, funext_iff, Function.comp_apply, leaf_decode]
  · intro x _ nx
    apply if_neg
    intro valid
    apply nx
    exact (decode_word empty single ne x).symm.trans (congrArg _ valid.1)

end Leaf

/-- An automaton expression records the actual state map at each type of node.
The vertex set of an internal node is the disjoint sum of the child vertex sets. -/
inductive Plan (Q : Type*) : (V : Type) → [Fintype V] → [DecidableEq V] → Type _ where
  | leaf (empty single : Q) (ne : empty ≠ single) : Plan Q Unit
  | node {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
      (δ : Q × Q → Q) (L : Plan Q V) (R : Plan Q W) : Plan Q (V ⊕ W)

namespace Plan
variable {Z : Type} [Fintype Z] [DecidableEq Z]

def run (T : Plan Q Z) : Finset Z → Q :=
  Plan.rec (motive := fun W _ _ _ ↦ Finset W → Q) (fun e s _ ↦ leafState e s)
    (fun δ _ _ l r x ↦ δ (l x.toLeft, r x.toRight)) T

variable [Fintype Q] [DecidableEq Q]

def table (a b : ℕ) (T : Plan Q Z) : Slots a b Q → Grade → ℕ :=
  Plan.rec (motive := fun _ _ _ _ ↦ Slots a b Q → Grade → ℕ) (fun e s _ ↦ leafTable e s)
    (fun δ _ _ l r ↦ mergeTable δ l r) T

/-- The table computes the exact fiber of the state word and the joint score. -/
theorem table_correct (a b : ℕ) (T : Plan Q Z) :
    T.table a b = tally T.run score := by
  induction T with
  | leaf e s ne => exact leaf_correct e s ne
  | node δ l r ihl ihr =>
    change mergeTable δ (l.table a b) (r.table a b) = _
    rw [ihl, ihr]
    exact merge_vertex δ l.run r.run

/-- The table really depends only on the two histograms and the requested grade. -/
theorem table_hist (T : Plan Q Z) (p q : Slots a b Q) (t : Grade)
    (ha : multiplicity p.1 = multiplicity q.1) (hb : multiplicity p.2 = multiplicity q.2) :
    T.table a b p t = T.table a b q t := by
  rw [table_correct]
  exact tally_hist T.run score score_symm p q t ha hb

/-- The accepted root count equals the two-class weighted subset count. -/
theorem root_correct (a b : ℕ) (T : Plan Q Z) (ok : Q → Bool) (t : Grade) :
    acceptTable ok (T.table a b) t = rootCount a b (ok ∘ T.run) t := by
  rw [table_correct, acceptTable_correct]

end Plan
end
end Path103.Tables

#print axioms Path103.Tables.score_sum
#print axioms Path103.Tables.leaf_correct
#print axioms Path103.Tables.Plan.table_correct
#print axioms Path103.Tables.Plan.table_hist
#print axioms Path103.Tables.Plan.root_correct
