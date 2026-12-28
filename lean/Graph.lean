import Compression
import Pairing
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
Graph specialization of the signed identity. The order in which a path is
traversed is an existential witness in Prop, not part of a path object.
-/
namespace Path103
open Finset Equiv
open scoped Classical
noncomputable section

variable {V : Type*}

/-- The induced graph on X is exactly a nonempty path, including one vertex. -/
def IsInducedPathSet (G : SimpleGraph V) (X : Finset V) : Prop :=
  X.Nonempty ∧ ∃ e : Fin X.card ≃ X,
    ∀ i j, G.Adj (e i).val (e j).val ↔ (i.val+1 = j.val ∨ j.val+1 = i.val)

/-- Equality is equality of vertex sets. -/
abbrev PathSet (G : SimpleGraph V) := { X : Finset V // IsInducedPathSet G X }

variable [Fintype V] [DecidableEq V]

def unorderedCount (G : SimpleGraph V) (k u s : ℕ) : ℕ :=
  (univ.filter (fun T : Finset (PathSet G) ↦
    T.card = k ∧ setProfile Subtype.val T = (u,s))).card

/-- The signed sum, before any fast grouping. No graph class assumption is needed. -/
def fixedSum (G : SimpleGraph V) (k u s : ℕ) : ℤ :=
  ∑ σ : Perm (Fin k),
    ∑ f : Fin k → PathSet G with namedProfile Subtype.val f = (u,s), weight f σ

theorem graph_filter (G : SimpleGraph V) (k u s : ℕ) :
    fixedSum G k u s = (k.factorial : ℤ) * unorderedCount G k u s :=
  joint_cell (fun p : PathSet G ↦ p.val) k u s

theorem exact_division (G : SimpleGraph V) (k u s : ℕ) :
    (k.factorial : ℤ) ∣ fixedSum G k u s :=
  ⟨_, graph_filter G k u s⟩

end
end Path103

#print axioms Path103.graph_filter
#print axioms Path103.exact_division
