import Expression
import Arms

namespace Path103.Geometry
open Finset State Tables

variable {V : Type*} {G : SimpleGraph V}

theorem states_card : Fintype.card State = 6 := by decide

theorem live_card : Fintype.card {q : State // q ≠ X} = 5 := by decide

theorem allowed_pairs :
    let qs := [S,P,D,F]
    let count := fun o ↦ ((qs.product qs).filter fun p ↦ delta o p.1 p.2 != X).length
    count .U = 4 ∧ count .J = 6 ∧ count .A = 6 := by decide

theorem attach_only (q : State) : delta .A q D ≠ X ↔ q = S := by
  cases q <;> decide

namespace Expr

/-- Executable evaluator on original labels, without a path oracle. -/
def eval (f : V → Bool) : Expr V → State
  | leaf x => if f x then S else E
  | node o l r => delta o (eval f l) (eval f r)

def nodes : Expr V → ℕ
  | leaf _ => 1
  | node _ l r => l.nodes + r.nodes + 1

theorem nodes_eq (t : Expr V) : t.nodes + 1 = 2 * Fintype.card t.Z := by
  induction t with
  | leaf x => exact (show 1 + 1 = 2 * Fintype.card Unit by simp)
  | node o l r hl hr =>
    change l.nodes + r.nodes + 1 + 1 = 2 * Fintype.card (l.Z ⊕ r.Z)
    rw [Fintype.card_sum]
    omega

theorem size [Fintype V] {t : Expr V} (h : Legal G t) (all : ∀ x, x ∈ t.vertices) :
    t.nodes = 2 * Fintype.card V - 1 := by
  have eq := t.nodes_eq
  rw [Fintype.card_congr (equiv h all)] at eq
  omega

def chosen (f : V → Bool) (t : Expr V) := univ.filter (fun i : t.Z ↦ f (t.label i))

theorem eval_eq (t : Expr V) (f : V → Bool) : eval f t = t.plan.run (chosen f t) := by
  induction t with
  | leaf x =>
    change (if f x then S else E) = leafState E S (univ.filter (fun _ : Unit ↦ f x))
    cases hx : f x <;> simp [leafState]
  | node o l r ihl ihr =>
    let z : Finset (l.Z ⊕ r.Z) := univ.filter (fun i ↦ f (Sum.elim l.label r.label i))
    have el : z.toLeft = chosen f l := by ext; simp [z,chosen]
    have er : z.toRight = chosen f r := by ext; simp [z,chosen]
    change delta o (eval f l) (eval f r) = delta o (l.plan.run z.toLeft) (r.plan.run z.toRight)
    rw [el,er,ihl,ihr]

theorem evaluate [DecidableEq V] {t : Expr V} (h : Legal G t) (all : ∀ x, x ∈ t.vertices)
    (A : Finset V) :
    accept (eval (fun x ↦ decide (x ∈ A)) t) ↔ IsInducedPathSet G A := by
  rw [eval_eq,root h all]
  have eq : (chosen (fun x ↦ decide (x ∈ A)) t).map (equiv h all).toEmbedding = A := by
    ext x
    simp only [mem_map,chosen,mem_filter,mem_univ,true_and,decide_eq_true_eq]
    change (∃ i : t.Z, t.label i ∈ A ∧ t.label i = x) ↔ x ∈ A
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact hi
    · intro hx
      obtain ⟨i,hi⟩ := (t.covers x).mp (all x)
      exact ⟨i,by rwa [hi],hi⟩
  rw [eq]

/-- A dead child cannot occur on a run with an accepting root. -/
def allLive (f : V → Bool) : Expr V → Prop
  | leaf x => eval f (leaf x) ≠ X
  | node o l r => eval f (node o l r) ≠ X ∧ allLive f l ∧ allLive f r

theorem live_iff (t : Expr V) (f : V → Bool) : allLive f t ↔ eval f t ≠ X := by
  induction t with
  | leaf x => rfl
  | node o l r hl hr =>
    rw [allLive,hl,hr]
    exact ⟨And.left,fun h ↦ ⟨h,fun e ↦ h (by rw [eval,e,dead_left]),
      fun e ↦ h (by rw [eval,e,dead_right])⟩⟩

theorem path_live [DecidableEq V] {t : Expr V} (h : Legal G t) (all : ∀ x, x ∈ t.vertices)
    {A : Finset V} (hp : IsInducedPathSet G A) : allLive (fun x ↦ decide (x ∈ A)) t := by
  rw [live_iff]
  intro e
  have a := (evaluate h all A).mpr hp
  rw [e] at a
  exact (by decide : ¬accept X) a

end Expr

#print axioms Expr.evaluate
#print axioms Expr.path_live
#print axioms Expr.size
#print axioms allowed_pairs
#print axioms live_card
