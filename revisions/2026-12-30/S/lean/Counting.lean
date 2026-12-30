import Bounds
import Relabel
import Expression
import CycleEval

/-! The cell formula uses only the input expression. Its correctness theorem
has no path recognizer, sign, table or division oracle as a hypothesis. -/
namespace Path103
open Finset Geometry
open scoped Classical
noncomputable section

def finalState (q : State) : Bool := decide (accept q)

variable {V : Type} (t : Expr V)

def joint (k u s : ℕ) : ℕ :=
  ((∑ z ∈ types k, Cycles.evalCoeff k z.1 z.2 *
    (evalTable t.plan finalState z.1 z.2 u s : ℤ)) / (k.factorial : ℤ)).toNat

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V)

theorem exact_joint (h : Expr.Legal G t) (all : ∀ x, x ∈ t.vertices) (k u s : ℕ) :
    joint t k u s = unorderedCount G k u s := by
  have hc : ∀ k a b, Cycles.evalCoeff k a b = coeff k a b := Cycles.evalCoeff_eq
  unfold joint
  simp_rw [hc]
  apply plan_cell G (Expr.equiv h all) t.plan finalState
  intro A
  simpa only [finalState, decide_eq_true_eq] using Expr.root h all A

/-- The same expression supplies all output cells at once. -/
theorem all_cells (h : Expr.Legal G t) (all : ∀ x, x ∈ t.vertices) :
    joint t = unorderedCount G := by
  funext k u s
  exact exact_joint t G h all k u s

end
end Path103
#print axioms Path103.all_cells
#print axioms Path103.exact_joint
