import Transition
import TableVertices

namespace Path103.Geometry
open Finset State Tables
open scoped Classical

variable {V : Type*}

inductive Expr (V : Type*) where
  | leaf (x : V)
  | node (o : Op) (l r : Expr V)

namespace Expr

def Z : Expr V → Type
  | leaf _ => Unit
  | node _ l r => l.Z ⊕ r.Z

instance ft : (t : Expr V) → Fintype t.Z
  | leaf _ => inferInstanceAs (Fintype Unit)
  | node _ l r =>
    letI := ft l
    letI := ft r
    inferInstanceAs (Fintype (l.Z ⊕ r.Z))

instance de : (t : Expr V) → DecidableEq t.Z
  | leaf _ => inferInstanceAs (DecidableEq Unit)
  | node _ l r =>
    letI := de l
    letI := de r
    inferInstanceAs (DecidableEq (l.Z ⊕ r.Z))

def plan : (t : Expr V) → Plan State t.Z
  | leaf _ => Plan.leaf E S (by decide)
  | node o l r => Plan.node (fun p ↦ delta o p.1 p.2) l.plan r.plan

def label : (t : Expr V) → t.Z → V
  | leaf x => fun _ ↦ x
  | node _ l r => Sum.elim l.label r.label

noncomputable section

def vertices : Expr V → Finset V
  | leaf x => {x}
  | node _ l r => l.vertices ∪ r.vertices

def active : Expr V → Finset V
  | leaf x => {x}
  | node o l r => marks o l.active r.active

def Legal (G : SimpleGraph V) : Expr V → Prop
  | leaf _ => True
  | node o l r => Legal G l ∧ Legal G r ∧
      Cut G l.vertices r.vertices l.active r.active (o ≠ .U)

def selected (t : Expr V) (A : Finset t.Z) : Finset V := A.image t.label

variable {G : SimpleGraph V} {t l r : Expr V} {o : Op}

theorem covers (t : Expr V) (x : V) : x ∈ t.vertices ↔ ∃ i : t.Z, t.label i = x := by
  induction t with
  | leaf v => simp [vertices,label,eq_comm,Z]
  | node o l r ihl ihr =>
    change x ∈ l.vertices ∪ r.vertices ↔ ∃ i : l.Z ⊕ r.Z, Sum.elim l.label r.label i = x
    simp [ihl,ihr,Sum.exists]

theorem label_mem (t : Expr V) (i : t.Z) : t.label i ∈ t.vertices :=
  (t.covers _).mpr ⟨i,rfl⟩

theorem selected_sub (t : Expr V) (A : Finset t.Z) : t.selected A ⊆ t.vertices := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact t.label_mem i

theorem Legal.inj (h : Legal G t) : Function.Injective t.label := by
  induction t with
  | leaf v => exact fun _ _ _ ↦ @Subsingleton.elim Unit _ _ _
  | node o l r ihl ihr =>
    obtain ⟨hl,hr,hc⟩ := h
    change Function.Injective (Sum.elim l.label r.label)
    rintro (x | x) (y | y) he
    · exact congrArg Sum.inl (ihl hl he)
    · have e : l.label x = r.label y := he
      exact (disjoint_left.mp hc.dis (l.label_mem x) (e.symm ▸ r.label_mem y)).elim
    · have e : r.label x = l.label y := he
      exact (disjoint_left.mp hc.dis (l.label_mem y) (e ▸ r.label_mem x)).elim
    · exact congrArg Sum.inr (ihr hr he)

theorem selected_node (A : Finset (l.Z ⊕ r.Z)) :
    (node o l r).selected A = l.selected A.toLeft ∪ r.selected A.toRight := by
  change A.image (Sum.elim l.label r.label) = _
  ext x
  simp [selected,Sum.exists]

theorem marked_node (h : Cut G l.vertices r.vertices l.active r.active (o ≠ .U))
    (A : Finset l.Z) (B : Finset r.Z) :
    (l.selected A ∪ r.selected B) ∩ (node o l r).active =
      marks o (l.selected A ∩ l.active) (r.selected B ∩ r.active) := by
  ext x
  have hl : x ∈ l.selected A → x ∉ r.active := fun hx hr ↦
    disjoint_left.mp h.dis (l.selected_sub A hx) (h.right hr)
  have hr : x ∈ r.selected B → x ∉ l.active := fun hx hl ↦
    disjoint_left.mp h.dis (h.left hl) (r.selected_sub B hx)
  simp only [active,marks]
  split_ifs <;> simp only [mem_inter,mem_union] <;> tauto

theorem restricted (h : Cut G l.vertices r.vertices l.active r.active (o ≠ .U))
    (A : Finset l.Z) (B : Finset r.Z) :
    Cut G (l.selected A) (r.selected B) (l.selected A ∩ l.active)
      (r.selected B ∩ r.active) (o ≠ .U) := by
  refine ⟨h.dis.mono (l.selected_sub A) (r.selected_sub B), inter_subset_left,
    inter_subset_left,?_⟩
  intro x hx y hy
  rw [h.edge (l.selected_sub A hx) (r.selected_sub B hy)]
  simp [hx,hy]

theorem run_correct (h : Legal G t) (A : Finset t.Z) :
    t.plan.run A = classify G (t.selected A) (t.selected A ∩ t.active) := by
  induction t with
  | leaf v =>
    change Finset Unit at A
    change leafState E S A = classify G (A.image (fun _ : Unit ↦ v))
      (A.image (fun _ : Unit ↦ v) ∩ {v})
    by_cases hA : () ∈ A
    · have e : A.image (fun _ : Unit ↦ v) = {v} := by ext; simp [hA,eq_comm]
      simp [leafState,hA,e,classify_leaf]
    · have e : A = ∅ := by ext; simp [hA]
      simp [leafState,e,classify]
  | node o l r ihl ihr =>
    obtain ⟨hl,hr,hc⟩ := h
    rw [selected_node (l := l) (r := r) (o := o) A]
    change Finset (l.Z ⊕ r.Z) at A
    change delta o (l.plan.run A.toLeft) (r.plan.run A.toRight) = _
    rw [ihl hl,ihr hr,marked_node hc,(restricted hc _ _).classify_union]

def equiv (h : Legal G t) (all : ∀ x, x ∈ t.vertices) : t.Z ≃ V :=
  Equiv.ofBijective t.label ⟨h.inj,fun x ↦ (t.covers x).mp (all x)⟩

theorem root (h : Legal G t) (all : ∀ x, x ∈ t.vertices) (A : Finset t.Z) :
    accept (t.plan.run A) ↔ IsInducedPathSet G (A.map (equiv h all).toEmbedding) := by
  rw [run_correct h,root_accept,map_eq_image]
  rfl

theorem legal_plan (h : Legal G t) (all : ∀ x, x ∈ t.vertices) :
    ∃ (Z : Type) (_ : Fintype Z) (_ : DecidableEq Z) (e : Z ≃ V) (T : Plan State Z),
      ∀ A : Finset Z, accept (T.run A) ↔ IsInducedPathSet G (A.map e.toEmbedding) :=
  ⟨t.Z,ft t,de t,equiv h all,t.plan,root h all⟩

#print axioms run_correct
#print axioms root
#print axioms legal_plan
