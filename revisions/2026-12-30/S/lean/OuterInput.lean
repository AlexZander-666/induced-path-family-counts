import OuterBudget
import Input

/-! Optional input checking. The expression is a tree over a finite label type.
The charge for each adjacency query allows a scan of a full indexed n-by-n grid.
No running-time claim is made about an arbitrary DecidableRel implementation. -/
namespace Path103.Outer
open Geometry Geometry.Expr Finset

variable {V : Type}

def cutSteps (n m : ℕ) :=
  8 + n*(8*m+8) + n*n*(16*m + 8*n*n + 16)

theorem cutSteps_mono (n : ℕ) {i j : ℕ} (h : i ≤ j) :
    cutSteps n i ≤ cutSteps n j := by
  unfold cutSteps
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
    (Nat.mul_le_mul_left _ (by omega))

variable [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Evaluate both children and the cut, reserving the full domains of both
universal quantifiers even when the Boolean tests would short-circuit. -/
def treeTrace : Expr V → Bool × ℕ
  | .leaf _ => (true,1)
  | .node o l r =>
    let p := treeTrace l
    let q := treeTrace r
    (p.1 && (q.1 && checkCut G o l r),
      p.2 + q.2 + cutSteps (Fintype.card V) (visits l + visits r))

theorem treeTrace_eq (t : Expr V) : (treeTrace G t).1 = checkTree G t := by
  induction t with
  | leaf => rfl
  | node o l r hl hr => simp only [treeTrace, checkTree, hl, hr]

theorem treeTrace_steps (t : Expr V) (m : ℕ) (hm : visits t ≤ m) :
    (treeTrace G t).2 ≤ visits t * cutSteps (Fintype.card V) m := by
  induction t with
  | leaf =>
    simp only [visits, treeTrace, one_mul, cutSteps]
    omega
  | node o l r hl hr =>
    rw [visits] at hm
    simp only [treeTrace, visits, Nat.add_mul, one_mul]
    exact Nat.add_le_add (Nat.add_le_add (hl (by omega)) (hr (by omega)))
      (cutSteps_mono _ (by omega))

def inputTrace (t : Expr V) : Bool × ℕ :=
  let p := treeTrace G t
  (p.1 && decide (∀ x, hasVertex x t),
    (p.2 + Fintype.card V*(8*visits t + 4) + 2)*unitFee (Fintype.card V))

theorem inputTrace_eq (t : Expr V) : (inputTrace G t).1 = checkInput G t := by
  simp only [inputTrace, treeTrace_eq, checkInput]

def inputBound (n : ℕ) :=
  (2*n * cutSteps n (2*n) + n*(8*(2*n) + 4) + 2)*unitFee n

theorem inputTrace_bound {t : Expr V} (h : checkInput G t) :
    (inputTrace G t).2 ≤ inputBound (Fintype.card V) := by
  obtain ⟨hl,ha⟩ := (checkInput_iff G t).mp h
  have hv := visits_eq t
  rw [order_eq hl ha] at hv
  have ht : visits t ≤ 2*Fintype.card V := by omega
  have hs := (treeTrace_steps G t _ ht).trans (Nat.mul_le_mul_right _ ht)
  unfold inputTrace inputBound
  dsimp only
  apply Nat.mul_le_mul_right
  exact Nat.add_le_add (Nat.add_le_add hs (Nat.mul_le_mul_left _ (by omega))) le_rfl

def checked (t : Expr V) : Option (Finset (Cell × ℕ)) × ℕ :=
  let r := inputTrace G t
  if r.1 then
    let p := program t
    (some p.1, r.2 + p.2)
  else (none,r.2)

theorem checked_contract {t : Expr V} (h : checkInput G t) :
    (checked G t).1 = some (runAll t) ∧
    (checked G t).2 ≤ inputBound (Fintype.card V) + nonTable (Fintype.card V) := by
  obtain ⟨hl,ha⟩ := (checkInput_iff G t).mp h
  simp only [checked, inputTrace_eq G t |>.trans h, if_true, program_eq]
  exact ⟨trivial, Nat.add_le_add (inputTrace_bound G h) (outer_contract hl ha).2.1⟩

end Path103.Outer
#print axioms Path103.Outer.checked_contract
