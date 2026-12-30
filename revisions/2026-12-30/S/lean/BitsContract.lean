import BitsWidths
import BitsCost

namespace Path103.Five.BitsCost
open Geometry Tables Finset Meter
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : Expr V} {n B : ℕ}

def priced (K B : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (d : Expr V) :=
  (solve G d,front G d B + mainFee K (padded d (leaves d)) (capacity (leaves d)) (leaves d))

def peak (B : ℕ) (d : Expr V) :=
  space B (capacity (leaves d)) (leaves d)

omit [Fintype V] [DecidableEq V] in
theorem peak_bound (t : Expr V) (hb : leaves t ≤ B) : peak B t ≤ spaceMax B :=
  Nat.add_le_add le_rfl (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (poly_mono (caps_poly 1).1 hb))
    (poly_mono (unit_poly (Poly.var.add (Poly.const 6))).1 hb))

theorem indexed (K : ℕ) (h : Supplied G d) (hb : Fintype.card V ≤ B) :
    Poly (timeMax K) ∧ Poly spaceMax ∧
    (priced K B G d).1 = some (output d) ∧
    (∀ k u s c : ℕ, ((k,u,s),c) ∈ output d ↔ k ≤ Fintype.card V ∧
      u ≤ Fintype.card V ∧ s ≤ u ∧ c = unorderedCount G k u s) ∧
    (priced K B G d).2 ≤ timeMax K B ∧ peak B d ≤ spaceMax B ∧
    (∀ z ∈ types (Fintype.card V), space B
      (words (slots z.1 z.2 (leaves d) d) (bank d).card (leaves d)) (leaves d) ≤ spaceMax B) ∧
    2 * (∑ p ∈ (output d).image (Outer.packet (Fintype.card V)), p.length) =
      (Fintype.card V+1)^2*(Fintype.card V+2)*(4*Outer.width (Fintype.card V)) := by
  obtain ⟨hl,ha⟩ := supplied_iff.mp h
  have hn := Outer.order_eq hl ha
  have hc := indexed_contract h
  exact ⟨(caps_poly K).2.2,(caps_poly K).2.1,hc.1,hc.2.1,charge h hb K,
    peak_bound d (hn.le.trans hb),fun z hz =>
      storage d (hn.le.trans hb) ((types_iff.mp hz).trans hn.ge),output_bits h⟩

theorem binary (K : ℕ) {names : Fin n → Binary.Bits} (hin : Function.Injective names)
    {H : SimpleGraph (Fin n)} [DecidableRel H.Adj] {t : Expr (Fin n)} (h : Supplied H t) :
    let input := Binary.encode names (Binary.matrix H) t
    Poly (timeMax K) ∧ Poly spaceMax ∧
    Binary.decode input = some (output t) ∧
    (∀ k u s c : ℕ, ((k,u,s),c) ∈ output t ↔ k ≤ n ∧ u ≤ n ∧ s ≤ u ∧
      c = unorderedCount H k u s) ∧
    (priced K input.length H t).2 ≤ timeMax K input.length ∧
    peak input.length t ≤ spaceMax input.length ∧
    (∀ i j : Fin n, (BitsWidths.Names.compare (names i) (names j)).2 ≤ input.length) := by
  have hc := Binary.binary_contract hin h
  have hb := (Fintype.card_fin n).le.trans hc.1
  have hm := indexed K h hb
  refine ⟨hm.1,hm.2.1,hc.2.1,hc.2.2.1,hm.2.2.2.2.1,hm.2.2.2.2.2.1,?_⟩
  intro i j
  have hw := BitsWidths.Names.name_bits names (Binary.matrix H) t i
  exact (BitsWidths.Names.compare_spec (names i) (names j)).2.trans (by omega)

end Path103.Five.BitsCost
