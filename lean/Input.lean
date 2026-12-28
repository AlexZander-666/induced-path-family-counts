import Runtime

namespace Path103.Geometry.Expr
open Finset State

variable {V : Type*} [DecidableEq V] {t : Expr V}

def hasVertex (x : V) : Expr V → Bool
  | leaf v => decide (x = v)
  | node _ l r => hasVertex x l || hasVertex x r

def hasMark (x : V) : Expr V → Bool
  | leaf v => decide (x = v)
  | node o l r => hasMark x l || (o != .A && hasMark x r)

@[simp] theorem vertex_iff (x : V) (t : Expr V) : hasVertex x t ↔ x ∈ t.vertices := by
  induction t with
  | leaf v => simp [hasVertex,vertices]
  | node o l r hl hr => simp [hasVertex,vertices,hl,hr]

@[simp] theorem mark_iff (x : V) (t : Expr V) : hasMark x t ↔ x ∈ t.active := by
  induction t with
  | leaf v => simp [hasMark,active]
  | node o l r hl hr => cases o <;> simp [hasMark,active,marks,hl,hr]

omit [DecidableEq V] in
theorem active_subset (t : Expr V) : t.active ⊆ t.vertices := by
  classical
  induction t with
  | leaf v => exact Subset.rfl
  | node o l r hl hr =>
    rw [active,marks,vertices]
    split
    · exact hl.trans subset_union_left
    · exact union_subset_union hl hr

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def checkCut (o : Op) (l r : Expr V) : Bool :=
  decide ((∀ x, hasVertex x l → ¬hasVertex x r) ∧
          (∀ x y, hasVertex x l → hasVertex y r →
            (G.Adj x y ↔ o ≠ .U ∧ hasMark x l ∧ hasMark y r)))

theorem checkCut_iff (o : Op) (l r : Expr V) :
    checkCut G o l r ↔ Cut G l.vertices r.vertices l.active r.active (o ≠ .U) := by
  simp only [checkCut,decide_eq_true_eq,vertex_iff,mark_iff]
  constructor
  · rintro ⟨hd,he⟩
    exact ⟨disjoint_left.mpr (fun _ hx ↦ hd _ hx), l.active_subset,r.active_subset,
      fun x hx y hy ↦ he x y hx hy⟩
  · intro h
    exact ⟨fun _ hx ↦ disjoint_left.mp h.dis hx,fun _ _ hx hy ↦ h.edge hx hy⟩

def checkTree : Expr V → Bool
  | leaf _ => true
  | node o l r => checkTree l && (checkTree r && checkCut G o l r)

theorem checkTree_iff (t : Expr V) : checkTree G t ↔ Legal G t := by
  induction t with
  | leaf v => simp [checkTree,Legal]
  | node o l r hl hr => simp [checkTree,Legal,hl,hr,checkCut_iff]

def checkInput (t : Expr V) : Bool :=
  checkTree G t && decide (∀ x, hasVertex x t)

theorem checkInput_iff (t : Expr V) :
    checkInput G t ↔ Legal G t ∧ (∀ x, x ∈ t.vertices) := by
  simp [checkInput,checkTree_iff]

theorem checked_eval (h : checkInput G t) (A : Finset V) :
    accept (eval (fun x ↦ decide (x ∈ A)) t) ↔ IsInducedPathSet G A :=
  evaluate ((checkInput_iff G t).mp h).1 ((checkInput_iff G t).mp h).2 A

theorem checked_root (h : checkInput G t) :
    ∃ e : t.Z ≃ V, ∀ A : Finset t.Z,
      accept (t.plan.run A) ↔ IsInducedPathSet G (A.map e.toEmbedding) := by
  obtain ⟨hl,ha⟩ := (checkInput_iff G t).mp h
  exact ⟨equiv hl ha,root hl ha⟩

#print axioms checkInput_iff
#print axioms checked_root
#print axioms checked_eval

section Controls
/-- On two labels disjoint union and true twin distinguish the empty graph
from its complement. Omitted and duplicated labels both fail. -/
theorem input_controls :
    checkInput (⊥ : SimpleGraph Bool) (node .U (leaf false) (leaf true)) = true ∧
    checkInput (⊥ : SimpleGraph Bool) (node .J (leaf false) (leaf true)) = false ∧
    checkInput (⊤ : SimpleGraph Bool) (node .J (leaf false) (leaf true)) = true ∧
    checkInput (⊤ : SimpleGraph Bool) (node .A (leaf false) (leaf true)) = true ∧
    checkInput (⊤ : SimpleGraph Bool) (node .U (leaf false) (leaf true)) = false ∧
    checkInput (⊥ : SimpleGraph Bool) (leaf false) = false ∧
    checkInput (⊥ : SimpleGraph Bool) (node .U (leaf false)
      (node .U (leaf false) (leaf true))) = false := by decide

/-- Equal mark counts do not suffice. In the first child the two selected
vertices are adjacent, so joining the last singleton would produce a cycle. -/
theorem arm_controls :
    let a := leaf (0 : ℕ)
    let b := leaf 1
    let c := leaf 2
    let f := fun _ : ℕ ↦ true
    eval f (node .J (node .J a b) c) = X ∧
    eval f (node .J (node .U a b) c) = F ∧
    eval f (node .A c (node .U a b)) = F ∧
    eval (fun x ↦ x != 2) (node .A c (node .U a b)) = X ∧
    eval (fun x ↦ x != 2) (node .A c (node .J a b)) = F ∧
    eval (fun _ ↦ false) (node .A c (node .J a b)) = E := by decide
end Controls
#print axioms input_controls
#print axioms arm_controls
