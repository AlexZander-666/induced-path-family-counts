import OuterArithmetic

/-! Instrument the nested loops of runAll. We materialize the measured cell records once.
Their keys are injective. The outer output may therefore also be streamed in loop order.
The table call is charged separately by the caller, once per accepted shape per cell. -/
namespace Path103.Outer
open Geometry Tables Finset

variable {V : Type}

/-- Number of nodes visited by one traversal for leaves or compile. -/
def visits : Expr V → ℕ
  | .leaf _ => 1
  | .node _ l r => visits l + visits r + 1

theorem visits_eq (t : Expr V) : visits t + 1 = 2 * leaves t := by
  induction t with
  | leaf => rfl
  | node _ l r hl hr => rw [visits, leaves]; omega

def box (n : ℕ) : Finset Cell := range (n+1) ×ˢ square n

theorem box_card (n : ℕ) : (box n).card = (n+1)^3 := by
  simp only [box, square, card_product, card_range]
  ring

theorem square_card (n : ℕ) : (square n).card = (n+1)^2 := by
  simp [square, pow_two]

theorem keys_card_le (n : ℕ) : (outputKeys n).card ≤ (n+1)^3 :=
  (card_filter_le _ _).trans_eq (box_card n)

theorem shapes_card_le (k : ℕ) : (types k).card ≤ (k+1)^2 :=
  (card_filter_le _ _).trans_eq (square_card k)

private theorem triangle (n : ℕ) : 2 * ∑ i ∈ range n, (i+1) = n*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; ring

/-- Number of cells, including zero counts. -/
theorem keys_card (n : ℕ) : 2 * (outputKeys n).card = (n+1)^2 * (n+2) := by
  have hs (u : ℕ) (hu : u ∈ range (n+1)) :
      (∑ s ∈ range (n+1), if s ≤ u then 1 else 0) = u+1 := by
    rw [← card_filter]
    have e : (range (n+1)).filter (fun s ↦ s ≤ u) = range (u+1) := by
      ext i
      rw [mem_filter, mem_range, mem_range]
      rw [mem_range] at hu
      omega
    rw [e, card_range]
  rw [outputKeys, card_filter, sum_product]
  simp only [square, sum_product]
  have h : (∑ u ∈ range (n+1), ∑ s ∈ range (n+1), if s ≤ u then 1 else 0) =
      ∑ u ∈ range (n+1), (u+1) := sum_congr rfl hs
  change 2 * (∑ _ ∈ range (n+1), ∑ u ∈ range (n+1), ∑ s ∈ range (n+1),
    if s ≤ u then 1 else 0) = _
  rw [sum_const, card_range, smul_eq_mul, h, mul_left_comm, triangle]
  ring

/-- Shape selection includes rejected candidates. The charged constant covers
the two index iterations, pair construction, inequality test and list insertion. -/
def shapeScan (k : ℕ) := 12 * (square k).card + 4*(k+1) + 1

/-- Charge two tree walks per term, coefficient evaluation, product and addition.
The factor eight permits list construction and index bookkeeping per measured step.
The per-term table construction and lookup do not enter this counter. -/
def termTrace (t : Expr V) (c : Cell) (z : Shape) : ℤ × ℕ :=
  let p := coefficient c.1 z.1 z.2
  (p.1 * value t c z, 8 * (p.2 + 2*visits t + 6) * unitFee (leaves t))

def traceSum (t : Expr V) (c : Cell) (A : Finset Shape) : ℤ × ℕ :=
  ∑ z ∈ A, termTrace t c z

theorem traceSum_eq (t : Expr V) (c : Cell) (A : Finset Shape) :
    (traceSum t c A).1 = subtotal t c A := by
  simp only [traceSum, Prod.fst_sum, termTrace, coefficient_eq, subtotal, term]

/-- A sign or zero marker per field, plus each field's binary magnitude.
Records may equivalently be padded to four fixed-width words. -/
def recordBits (c : Cell) (v : ℕ) := c.1.size + c.2.1.size + c.2.2.size + v.size + 4

def cellTrace (t : Expr V) (c : Cell) : ℕ × ℕ :=
  let p := traceSum t c (types c.1)
  let f := fact c.1
  let v := (p.1 / (f.1 : ℤ)).toNat
  (v, p.2 + (shapeScan c.1 + 4*f.2 + 8)*unitFee (leaves t) + recordBits c v)

theorem cellTrace_eq (t : Expr V) (c : Cell) :
    (cellTrace t c).1 = runCell t c.1 c.2.1 c.2.2 := by
  simp only [cellTrace, traceSum_eq, fact_spec, quotient_eq]

def entries (t : Expr V) : Finset (Cell × ℕ × ℕ) :=
  (outputKeys (leaves t)).image (fun c ↦ (c, cellTrace t c))

/-- Scan the entire candidate product, build the ranges and the output keys.
Allow two quadratic duplicate-removal passes even though the keys are unique. -/
def setup (t : Expr V) :=
  let n := leaves t
  (visits t + 16 * ((box n).card + (square n).card + n + 1) +
    16 * (outputKeys n).card ^ 2) * unitFee n

def program (t : Expr V) : Finset (Cell × ℕ) × ℕ :=
  let e := entries t
  (e.image (fun r ↦ (r.1,r.2.1)), setup t + ∑ r ∈ e, r.2.2)

theorem program_eq (t : Expr V) : (program t).1 = runAll t := by
  simp only [program, entries, image_image, Function.comp_def, cellTrace_eq, runAll]

theorem program_cost (t : Expr V) :
    (program t).2 = setup t + ∑ c ∈ outputKeys (leaves t), (cellTrace t c).2 := by
  unfold program entries
  dsimp only
  rw [sum_image (fun _ _ _ _ e ↦ congrArg Prod.fst e)]

theorem output_card (t : Expr V) :
    2 * (runAll t).card = (leaves t+1)^2 * (leaves t+2) := by
  rw [runAll, card_image_of_injective _ (fun _ _ e ↦ congrArg Prod.fst e), keys_card]

end Path103.Outer
#print axioms Path103.Outer.program_eq
#print axioms Path103.Outer.program_cost
#print axioms Path103.Outer.output_card
