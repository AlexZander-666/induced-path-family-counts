import BitsStore
import BitsFrame

/-! Padded odometers for all trials, including rejected ones. The bit tariff
is a separate sequential-scan model, parameterized by the fixed local budget.
All polynomial witnesses are independent of the graph and the label names. -/
namespace Path103.Five.BitsCost
open Finset Tables Geometry Meter
variable {V : Type} {a b n B : ℕ}

theorem paper_pair (o : Op) (ha : a ≤ n) (hb : b ≤ n) :
    (paperTrials o a n ×ˢ paperTrials o b n).card ≤ (n+1)^28 ∧
    ((paperTrials o a n).filter (valid o) ×ˢ
      ((paperTrials o b n).filter (valid o) ×ˢ grades n)) = steps o a b n := by
  rw [same_passed o ha,same_passed o hb,card_product,show 28 = 14+14 by rfl,pow_add]
  exact ⟨Nat.mul_le_mul (paper_bound o ha) (paper_bound o hb),rfl⟩

def localBox (n : ℕ) := (n+1)^10 + (n+1)^28 + (n+1)^32
def padded (d : Expr V) (n : ℕ) :=
  (n+1)^2 * (d.nodes * localBox n + (n+1)^10) + (n+1)^5

theorem tree_box (d : Expr V) (ha : a ≤ n) (hb : b ≤ n) :
    treeVisits a b n d ≤ d.nodes * localBox n := by
  have h := domain_bound ha hb
  induction d with
  | leaf i =>
    rw [treeVisits,Expr.nodes,one_mul,localBox]
    omega
  | node o l r il ir =>
    rw [treeVisits,Expr.nodes,add_mul,add_mul,one_mul]
    exact Nat.add_le_add (Nat.add_le_add il ir)
      (Nat.add_le_add (Nat.add_le_add h (pair_bound o ha hb)) (step_bound o ha hb))

theorem padded_covers (d : Expr V) : visits d ≤ padded d (leaves d) := by
  refine Nat.add_le_add (Outer.sum_budget (Outer.shapes_card_le _) ?_) (final_bound _)
  intro z hz
  have h := types_iff.mp hz
  exact Nat.add_le_add (tree_box d (by omega) (by omega))
    (root_visit_bound (by omega) (by omega))

theorem padded_bound (d : Expr V) : padded d (leaves d) ≤ 8*(leaves d+1)^35 := by
  let x := leaves d+1
  have hx : 0 < x := Nat.succ_pos _
  have h10 := Nat.pow_le_pow_right hx (by decide : 10 ≤ 32)
  have h28 := Nat.pow_le_pow_right hx (by decide : 28 ≤ 32)
  have hl : localBox (leaves d) ≤ 3*x^32 := by
    change x^10 + x^28 + x^32 ≤ _
    omega
  have ht := Nat.mul_le_mul (nodes_bound d) hl
  have hr := Nat.pow_le_pow_right hx (by decide : 10 ≤ 33)
  have hf := Nat.pow_le_pow_right hx (by decide : 5 ≤ 35)
  refine (Nat.add_le_add (Nat.mul_le_mul_left (x^2) (Nat.add_le_add ht hr)) hf).trans_eq ?_
  change x^2 * (2*x * (3*x^32) + x^33) + x^35 = 8*x^35
  ring

/-- 11 fields per local row and one node tag. Five per bank row.
The remainder covers three coefficient arrays, tree, indexed input,
a constant workspace and the optional output buffer. -/
def extra (n : ℕ) := 1024*(n+1)^3
def words (s r n : ℕ) := 12*s + 5*r + extra n
def capacity (n : ℕ) := words (2*(n+1)^11) ((n+1)^4) n
def space (B m n : ℕ) := 8*(B+1) + 2*m * Outer.word (n+6)
def spaceMax (B : ℕ) := space B (capacity B) B

def namesFee (B n : ℕ) := 1024*(B+1)^2*((2*n+1)^2+1)
def front (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (d : Expr V) (B : ℕ) := namesFee B (Fintype.card V) + (Outer.inputTrace G d).2
def tick (K m n : ℕ) := (K+1) * (m+1) * Outer.unitFee (n+6)
def mainFee (K p m n : ℕ) := (p+extra n) * tick K m n
def timeMax (K B : ℕ) := namesFee B B + Outer.inputBound B +
    mainFee K (8*(B+1)^35) (capacity B) B

theorem poly_mono {f : ℕ → ℕ} (h : Poly f) : Monotone f := by
  induction h with
  | var => exact monotone_id
  | const _ => exact monotone_const
  | add _ _ l r => exact fun _ _ h => Nat.add_le_add (l h) (r h)
  | mul _ _ l r => exact fun _ _ h => Nat.mul_le_mul (l h) (r h)
  | pow k _ ih => exact fun _ _ h => Nat.pow_le_pow_left (ih h) k

theorem unit_poly {f : ℕ → ℕ} (hf : Poly f) :
    Poly (fun n => Outer.word (f n)) ∧ Poly (fun n => Outer.unitFee (f n)) := by
  let c := Poly.const
  let hw := (((c 2).mul ((hf.add (c 2)).pow 2)).add (c 4)).add (c 1)
  exact ⟨hw,(c 64).mul (hw.pow 2)⟩

theorem input_poly : Poly Outer.inputBound := by
  let v := Poly.var
  let c := Poly.const
  let m := (c 2).mul v
  let cut := ((c 8).add (v.mul (((c 8).mul m).add (c 8)))).add
    ((v.mul v).mul ((((c 16).mul m).add (((c 8).mul v).mul v)).add (c 16)))
  exact (((m.mul cut).add (v.mul (((c 8).mul m).add (c 4)))).add (c 2)).mul (unit_poly v).2

theorem caps_poly (K : ℕ) :
    Poly capacity ∧ Poly spaceMax ∧ Poly (timeMax K) := by
  let v := Poly.var
  let c := Poly.const
  let x := v.add (c 1)
  let e := (c 1024).mul (x.pow 3)
  have m : Poly capacity :=
    (((c 12).mul ((c 2).mul (x.pow 11))).add ((c 5).mul (x.pow 4))).add e
  have w := unit_poly (v.add (c 6))
  let names := ((c 1024).mul (x.pow 2)).mul (((((c 2).mul v).add (c 1)).pow 2).add (c 1))
  let t := ((c (K+1)).mul (m.add (c 1))).mul w.2
  exact ⟨m,((c 8).mul x).add (((c 2).mul m).mul w.1),
    (names.add input_poly).add ((((c 8).mul (x.pow 35)).add e).mul t)⟩

theorem slots_fit (d : Expr V) (hz : a+2*b ≤ leaves d) (hb : leaves d ≤ B) :
    words (slots a b (leaves d) d) (bank d).card (leaves d) ≤ capacity B := by
  refine le_trans ?_ (poly_mono (caps_poly 1).1 hb)
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ (slots_bound d (by omega) (by omega)))
    (Nat.mul_le_mul_left _ (bank_bound d))) le_rfl

theorem charge {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {d : Expr V} (h : Supplied G d) (hb : Fintype.card V ≤ B) (K : ℕ) :
    front G d B + mainFee K (padded d (leaves d)) (capacity (leaves d)) (leaves d)
      ≤ timeMax K B := by
  have ht := (Outer.inputTrace_bound G (check_exact.mpr h)).trans (poly_mono input_poly hb)
  obtain ⟨hl,ha⟩ := supplied_iff.mp h
  have hn := (Outer.order_eq hl ha).le.trans hb
  refine Nat.add_le_add (Nat.add_le_add ?_ ht) (Nat.mul_le_mul (Nat.add_le_add ?_ ?_) ?_)
  · exact Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.pow_le_pow_left (Nat.add_le_add (Nat.mul_le_mul_left 2 hb) le_rfl) 2) le_rfl)
  · exact (padded_bound d).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hn) _))
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hn) _)
  · exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ (poly_mono (caps_poly K).1 hn)))
      (poly_mono (unit_poly (Poly.var.add (Poly.const 6))).2 hn)

theorem storage (d : Expr V) (hb : leaves d ≤ B) (hz : a+2*b ≤ leaves d) :
    space B (words (slots a b (leaves d) d) (bank d).card (leaves d)) (leaves d)
      ≤ spaceMax B :=
  Nat.add_le_add le_rfl (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (slots_fit d hz hb))
    (poly_mono (unit_poly (Poly.var.add (Poly.const 6))).1 hb))

end Path103.Five.BitsCost
