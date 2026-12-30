import FiveOutput
namespace Path103.Five
open Geometry Finset

variable {V : Type} {G : SimpleGraph V} {d l r : Expr V} {o : Op}

/-- The graph built on *positions* of leaves. Cross edges use both
children's active sets before A forgets right-hand activity. -/
def edges : (d : Expr V) → d.Z → d.Z → Prop
  | .leaf _ => fun _ _ => False
  | .node o l r => fun x y =>
    match (x : l.Z ⊕ r.Z), (y : l.Z ⊕ r.Z) with
    | .inl i, .inl j => edges l i j
    | .inr i, .inr j => edges r i j
    | .inl i, .inr j => o ≠ .U ∧ l.label i ∈ l.active ∧ r.label j ∈ r.active
    | .inr j, .inl i => o ≠ .U ∧ l.label i ∈ l.active ∧ r.label j ∈ r.active

def Builds (G : SimpleGraph V) (d : Expr V) :=
  ∀ i j : d.Z, G.Adj (d.label i) (d.label j) ↔ edges d i j

def Supplied (G : SimpleGraph V) (d : Expr V) := Function.Bijective d.label ∧ Builds G d

theorem builds (h : Expr.Legal G d) : Builds G d := by
  induction d with
  | leaf x =>
    intro i j
    change G.Adj x x ↔ False
    simp
  | node o l r il ir =>
    obtain ⟨hl,hr,hc⟩ := h
    intro i j
    change l.Z ⊕ r.Z at i j
    cases i with
    | inl x =>
      cases j with
      | inl y => exact il hl x y
      | inr y => exact hc.edge (l.label_mem x) (r.label_mem y)
    | inr x =>
      cases j with
      | inl y => exact Iff.trans (G.adj_comm _ _) (hc.edge (l.label_mem y) (r.label_mem x))
      | inr y => exact ir hr x y

theorem legal_of_builds (hin : Function.Injective d.label) (he : Builds G d) :
    Expr.Legal G d := by
  induction d with
  | leaf x => trivial
  | node o l r il ir =>
    change Function.Injective (Sum.elim l.label r.label) at hin
    refine ⟨il (fun i j h => Sum.inl.inj (hin (a₁ := .inl i) (a₂ := .inl j) h))
      (fun i j => he (Sum.inl i) (Sum.inl j)),
      ir (fun i j h => Sum.inr.inj (hin (a₁ := .inr i) (a₂ := .inr j) h))
      (fun i j => he (Sum.inr i) (Sum.inr j)),
      ⟨disjoint_left.mpr ?_,l.active_subset,r.active_subset,?_⟩⟩
    · intro v hv hw
      obtain ⟨i,hi⟩ := (l.covers v).mp hv
      obtain ⟨j,hj⟩ := (r.covers v).mp hw
      exact Sum.inl_ne_inr (hin (a₁ := .inl i) (a₂ := .inr j) (hi.trans hj.symm))
    · intro x hx y hy
      obtain ⟨i,rfl⟩ := (l.covers x).mp hx
      obtain ⟨j,rfl⟩ := (r.covers y).mp hy
      exact he (Sum.inl i) (Sum.inr j)

theorem supplied_iff : Supplied G d ↔ Expr.Legal G d ∧ ∀ x, x ∈ d.vertices :=
  ⟨fun h => ⟨legal_of_builds h.1.1 h.2,fun x => (d.covers x).mpr (h.1.2 x)⟩,
    fun h => ⟨⟨h.1.inj,fun x => (d.covers x).mp (h.2 x)⟩,builds h.1⟩⟩

theorem positive (d : Expr V) : 0 < leaves d := by
  induction d with
  | leaf => exact Nat.zero_lt_one
  | node _ _ _ hl _ => exact Nat.add_pos_left hl _


variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

theorem check_exact : Expr.checkInput G d = true ↔ Supplied G d :=
  (Expr.checkInput_iff G d).trans supplied_iff.symm

theorem reject : solve G d = none ↔ ¬Supplied G d := by
  simp [solve,check_exact]

/-- Exact interface on any supplied labelled decomposition. No input
hypothesis beyond the leaf bijection and equality of the constructed graph. -/
theorem supplied_output (h : Supplied G d) :
    0 < Fintype.card V ∧ d.nodes = 2 * Fintype.card V - 1 ∧
    solve G d = some (output d) ∧ output d = runAll d ∧
    (∀ k u s c : ℕ, ((k,u,s),c) ∈ output d ↔ k ≤ Fintype.card V ∧ u ≤ Fintype.card V ∧
      s ≤ u ∧ c = unorderedCount G k u s) ∧
    (∀ r ∈ output d, Outer.Fits (Fintype.card V) r) := by
  obtain ⟨hl,ha⟩ := supplied_iff.mp h
  exact ⟨(positive d).trans_eq (Outer.order_eq hl ha),Expr.size hl ha,
    all_cells G (check_exact.mpr h)⟩

omit [DecidableRel G.Adj] in
theorem output_bits (h : Supplied G d) :
    2 * (∑ p ∈ (output d).image (Outer.packet (Fintype.card V)), p.length) =
      (Fintype.card V+1)^2 * (Fintype.card V+2) * (4*Outer.width (Fintype.card V)) := by
  obtain ⟨hl,ha⟩ := supplied_iff.mp h
  rw [output_eq,← Outer.order_eq hl ha]
  exact Outer.packet_bits hl ha

def signed (B : Roots) (k u s : ℕ) (A : Finset (ℕ × ℕ)) : ℤ :=
  ∑ z ∈ A, Cycles.evalCoeff k z.1 z.2 * (lookup B z (u,s) : ℤ)

theorem partial_eq (h : Supplied G d) {k u s : ℕ} (hk : k ≤ Fintype.card V)
    (hu : u ≤ Fintype.card V) (hs : s ≤ u) {A : Finset (ℕ × ℕ)} (hA : A ⊆ types k) :
    signed (bank d) k u s A = partialNum G k u s A := by
  refine sum_congr rfl fun z hz => ?_
  rw [Cycles.evalCoeff_eq,roots_count G (check_exact.mpr h)
    ((types_iff.mp (hA hz)).trans hk) hu hs]
  rfl

theorem exact_sum (h : Supplied G d) {k u s : ℕ} (hk : k ≤ Fintype.card V)
    (hu : u ≤ Fintype.card V) (hs : s ≤ u) :
    signed (bank d) k u s (types k) = (k.factorial : ℤ) * unorderedCount G k u s := by
  rw [partial_eq h hk hu hs Subset.rfl]
  exact formula G k u s

theorem partial_signed (h : Supplied G d) {k u s : ℕ} (hk : k ≤ Fintype.card V)
    (hu : u ≤ Fintype.card V) (hs : s ≤ u) {A : Finset (ℕ × ℕ)} (hA : A ⊆ types k) :
    |signed (bank d) k u s A| ≤ (k.factorial : ℤ) * 2 ^ (Fintype.card V * k) ∧
    (signed (bank d) k u s A).natAbs < 2 ^ (2 * Fintype.card V ^ 2 + 1) := by
  rw [partial_eq h hk hu hs hA]
  exact ⟨before_cancel G k u s hA,quadratic_bits G k u s hk hA⟩
end Path103.Five
