import Work
import TableWork
import OuterBudget

/-! Full-grid cost model. A charged table visit includes bounded-size projections,
a fresh factorial loop for every array position, and word arithmetic. The price
does not model the Lean compiler or Python's object representation. -/
namespace Path103
open Geometry Tables Outer

namespace Meter
/-- One table record uses at most two 36-entry matrices, two six-entry
histograms, four score indices and a constant number of integer temporaries.
Charge 128 field groups, with a double loop over fields and a factorial pass. -/
def recordFee (n : ℕ) := 128^2 * (n+1) * unitFee (n+6)

def cap (n : ℕ) := (Tables.Work.gridCap 6 n + Work.readCap n) * recordFee n

def polynomial (n : ℕ) := nonTable n + (n+1)^3 * ((n+1)^2 * cap n)

variable {V : Type} (t : Expr V)

def fee (_ : Cell) (z : Shape) :=
  (Tables.Work.work z.1 z.2 (leaves t) finalState (compile t) + Work.readRows t z)
    * recordFee (leaves t)

def timed :=
  ((program t).1, (program t).2 + tableFees (leaves t) (fee t))

theorem fee_le (c : Cell) (hc : c ∈ outputKeys (leaves t)) (z : Shape)
    (hz : z ∈ types c.1) : fee t c z ≤ cap (leaves t) := by
  have h := (types_le hz).trans (output_mem.mp hc).1
  have hw := Tables.Work.work_bound t.plan finalState (leaves_eq t).symm.le
    (show z.1 ≤ leaves t by omega) (show z.2 ≤ leaves t by omega)
  rw [states_card, ← compile_eq] at hw
  exact Nat.mul_le_mul_right _ (Nat.add_le_add hw (Work.readRows_le t _ _ h))

theorem exact_output : (timed t).1 = runAll t := program_eq t

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V)

theorem total_cost (h : Expr.Legal G t) (ha : ∀ x, x ∈ t.vertices) :
    (timed t).2 ≤ polynomial (Fintype.card V) := by
  rw [← order_eq h ha]
  exact full_bound h ha (fee_le t)

/-- Fixed natural-coefficient polynomials, with the exponent chosen outside
the input. This inductive grammar excludes branch tests and input-dependent powers. -/
inductive Poly : (ℕ → ℕ) → Prop
  | var : Poly (fun n ↦ n)
  | const (k : ℕ) : Poly (fun _ ↦ k)
  | add {f g} : Poly f → Poly g → Poly (fun n ↦ f n + g n)
  | mul {f g} : Poly f → Poly g → Poly (fun n ↦ f n * g n)
  | pow {f} (k : ℕ) : Poly f → Poly (fun n ↦ f n ^ k)

theorem is_poly : Poly polynomial := by
  let v := Poly.var
  let c := Poly.const
  let x := v.add (c 1)
  let key := x.pow 14
  let d := x.pow 36
  let g := x.pow 6
  have issue {f : ℕ → ℕ} (k : ℕ) (h : Poly f) : Poly (fun n ↦ Tables.Work.issue k (f n)) :=
    (h.add (h.mul (c k))).add ((h.mul h).mul (c (k+1)))
  have setup {f : ℕ → ℕ} (k q : ℕ) (h : Poly f) :
      Poly (fun n ↦ Tables.Work.matrixSetup k q (f n)) :=
    (issue k h).add (h.mul (c (1+q*(1+k))))
  let sv := (((issue 6 g).add (issue 6 g)).add ((g.add g).mul (c 7))).add (issue 14 key)
  let j := setup 36 6 d
  let pair := j.add (d.mul ((c 1).add (j.add (d.mul ((c 1).add (x.pow 4))))))
  let node := sv.add (key.mul ((c 1).add pair))
  let r := (setup 6 2 g).add v
  let root := r.add (g.mul ((c 1).add (r.add g)))
  let grid := ((v.add v).mul node).add root
  let merge := key.mul (d.mul (d.mul ((x.pow 4).mul (key.add key))))
  let scan := (v.mul merge).add (g.mul (g.mul key))
  have unit {f : ℕ → ℕ} (h : Poly f) : Poly (fun n ↦ unitFee (f n)) :=
    (c 64).mul (((((c 2).mul ((h.add (c 2)).pow 2)).add (c 4)).add (c 1)).pow 2)
  let uf := unit v
  let recFee := ((c (128^2)).mul x).mul (unit (v.add (c 6)))
  let shape := ((c 8).mul (((((c 4).mul v).add ((c 5).mul (x.pow 3))).add
    (c 12)).add ((c 2).mul ((c 2).mul v)) |>.add (c 6))).mul uf
  let wordP := (((c 2).mul ((v.add (c 2)).pow 2)).add (c 4)).add (c 1)
  let extras := (((((c 12).mul (x.pow 2)).add ((c 4).mul x)).add (c 1)).add
    ((c 4).mul v)).add (c 8)
  let cell := (((x.pow 2).mul shape).add (extras.mul uf)).add ((c 4).mul wordP)
  let start := ((((c 2).mul v).add ((c 16).mul ((((x.pow 3).add (x.pow 2)).add v).add
    (c 1)))).add ((c 16).mul ((x.pow 3).pow 2))).mul uf
  exact (start.add ((x.pow 3).mul cell)).add
    ((x.pow 3).mul ((x.pow 2).mul ((grid.add scan).mul recFee)))

end Meter

/-- The same program and the same polynomial work for every labelled input.
The counted bit model and the original joint statistic are both explicit. -/
def Contract : Prop :=
  Meter.Poly Meter.polynomial ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (t : Expr V),
    Expr.Legal G t → (∀ x, x ∈ t.vertices) →
      (Meter.timed t).2 ≤ Meter.polynomial (Fintype.card V) ∧
      (Meter.timed t).1 = runAll t ∧
      ∀ k u s c : ℕ, ((k,u,s),c) ∈ runAll t ↔ k ≤ Fintype.card V ∧ u ≤ Fintype.card V ∧
        s ≤ u ∧ c = unorderedCount G k u s

theorem uniform : Contract :=
  ⟨Meter.is_poly, fun _ _ _ G t h ha ↦
    ⟨Meter.total_cost t G h ha, Meter.exact_output t, runAll_correct t G h ha⟩⟩

end Path103
#print axioms Path103.uniform
#print axioms Path103.Meter.is_poly
