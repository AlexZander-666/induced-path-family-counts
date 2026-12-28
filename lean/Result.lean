import Uniform
import OuterEncoding

/-! Full input, output and charged work. Each decoded table row has a unique
fixed-width binary representation, including zeros. -/
namespace Path103
open Geometry Outer Finset

def ioCap (n : ℕ) :=
  inputBound n + Meter.polynomial n + (n+1)^3 * (4*width n*unitFee n)

theorem io_poly : Meter.Poly ioCap := by
  let v := Meter.Poly.var
  let c := Meter.Poly.const
  let d := (c 2).mul v
  let m := (c 8).mul d
  let cut := ((c 8).add (v.mul (m.add (c 8)))).add
    ((v.mul v).mul ((((c 16).mul d).add (((c 8).mul v).mul v)).add (c 16)))
  let w := ((c 2).mul ((v.add (c 2)).pow 2)).add (c 4)
  let fee := (c 64).mul ((w.add (c 1)).pow 2)
  let inp := ((((d.mul cut).add (v.mul (m.add (c 4)))).add (c 2)).mul fee)
  exact (inp.add Meter.is_poly).add
    (((v.add (c 1)).pow 3).mul (((c 4).mul w).mul fee))

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (t : Expr V)

def ioWork :=
  (checked G t).2 + (∑ r ∈ runAll t, (packet (leaves t) r).length * unitFee (leaves t)) +
    tableFees (leaves t) (Meter.fee t)

theorem io_bound (h : Expr.Legal G t) (ha : ∀ x, x ∈ t.vertices) :
    ioWork G t ≤ ioCap (Fintype.card V) := by
  have h1 := checked_with_output (Expr.checkInput_iff G t |>.mpr ⟨h,ha⟩)
  have h2 := tableFees_le (Meter.fee_le t)
  rw [← order_eq h ha]
  unfold ioCap Meter.polynomial ioWork
  have perm (x y z w : ℕ) : x + y + z + w = x + (y+w) + z := by omega
  exact (Nat.add_le_add h1 h2).trans_eq (perm _ _ _ _)

def Original : Prop :=
  Meter.Poly ioCap ∧
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (d : Expr W), Expr.Legal H d → (∀ x, x ∈ d.vertices) →
    (checked H d).1 = some (runAll d) ∧
    ioWork H d ≤ ioCap (Fintype.card W) ∧
    (∀ r ∈ runAll d, Fits (leaves d) r) ∧
    (∀ k u s c : ℕ, ((k,u,s),c) ∈ runAll d ↔ k ≤ Fintype.card W ∧ u ≤ Fintype.card W ∧
      s ≤ u ∧ c = unorderedCount H k u s)

theorem original : Original := by
  refine ⟨io_poly, ?_⟩
  intro W _ _ H _ d h ha
  exact ⟨(checked_contract H ((Expr.checkInput_iff H d).mpr ⟨h,ha⟩)).1,
    io_bound H d h ha, fun _ hr ↦ fits_output h ha hr, runAll_correct d H h ha⟩

end Path103
#print axioms Path103.original
#print axioms Path103.io_poly
