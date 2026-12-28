import Counting
import TableCache

/-! Executable full-grid variant. The computation takes only a tree and natural numbers.
No quotient, graph oracle, arbitrary representative or enumeration of words is used. -/
namespace Path103
open Finset Geometry Tables
variable {V : Type}

def compile : Expr V → Code State
  | .leaf _ => .leaf .E .S
  | .node o l r => .node (fun p ↦ delta o p.1 p.2) (compile l) (compile r)

def leaves : Expr V → ℕ
  | .leaf _ => 1
  | .node _ l r => leaves l + leaves r

def runCell (t : Expr V) (k u s : ℕ) : ℕ :=
  ((∑ z ∈ types k, Cycles.evalCoeff k z.1 z.2 *
    ((compile t).count z.1 z.2 (leaves t) finalState (u,s) : ℤ)) / (k.factorial : ℤ)).toNat

def outputKeys (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range (n+1) ×ˢ square n).filter fun x ↦ x.2.2 ≤ x.2.1

def runAll (t : Expr V) : Finset ((ℕ × ℕ × ℕ) × ℕ) :=
  (outputKeys (leaves t)).image fun z ↦ (z, runCell t z.1 z.2.1 z.2.2)

theorem compile_eq (t : Expr V) : compile t = t.plan.code := by
  induction t with
  | leaf => rfl
  | node o l r il ir => rw [compile, il, ir]; rfl

theorem leaves_eq (t : Expr V) : leaves t = Fintype.card t.Z := by
  induction t with
  | leaf => exact (Fintype.card_unit).symm
  | node o l r il ir =>
    rw [leaves, il, ir]
    exact (Fintype.card_sum (α := l.Z) (β := r.Z)).symm

theorem cached_eq (t : Expr V) (a b u s : ℕ) (hu : u ≤ leaves t) (hs : s ≤ leaves t) :
    (compile t).count a b (leaves t) finalState (u,s) = evalTable t.plan finalState a b u s := by
  rw [compile_eq, Plan.cached_root _ _ _ _ (square_mem _ |>.mpr ⟨hu,hs⟩), evalTable,
    Plan.root_correct]

variable [Fintype V] [DecidableEq V] (t : Expr V) (G : SimpleGraph V)

theorem runCell_correct (h : Expr.Legal G t) (all : ∀ x, x ∈ t.vertices)
    (k u s : ℕ) (hu : u ≤ leaves t) (hs : s ≤ leaves t) :
    runCell t k u s = unorderedCount G k u s := by
  unfold runCell
  simp_rw [cached_eq t _ _ u s hu hs]
  exact exact_joint t G h all k u s

theorem runAll_correct (h : Expr.Legal G t) (all : ∀ x, x ∈ t.vertices)
    (k u s c : ℕ) :
    ((k,u,s),c) ∈ runAll t ↔ k ≤ Fintype.card V ∧ u ≤ Fintype.card V ∧
      s ≤ u ∧ c = unorderedCount G k u s := by
  have hn := (leaves_eq t).trans (Fintype.card_congr (Expr.equiv h all))
  rw [← hn]
  simp only [runAll, mem_image, outputKeys, mem_filter, mem_product, mem_range,
    Nat.lt_succ_iff, square_mem, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨k',u',s'⟩, ⟨⟨hk,hu,hs⟩,hle⟩, ⟨rfl,rfl,rfl⟩,rfl⟩
    exact ⟨hk,hu,hle,runCell_correct t G h all _ _ _ hu hs⟩
  · rintro ⟨hk,hu,hle,rfl⟩
    exact ⟨(k,u,s),⟨⟨hk,hu,hle.trans hu⟩,hle⟩,rfl,
      runCell_correct t G h all _ _ _ hu (hle.trans hu)⟩

end Path103
#print axioms Path103.runAll_correct
