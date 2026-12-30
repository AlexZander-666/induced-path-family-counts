import Refinement

/-! Typed local scratchpad for a streamed six-state visit.
No grid, node stack, output tape, or compiler heap lives in this scratchpad. -/
namespace Path103.Five.BitsFrame
open Geometry Tables Finset

abbrev Matrices := Bool × State × State
abbrev Margins := Bool × State
abbrev Parent := Margins ⊕ Fin 2
abbrev Stream := Matrices ⊕ Parent ⊕ Fin 4 ⊕ Margins ⊕ Fin 26
abbrev Buffered := Matrices ⊕ Parent ⊕ (Bool × Parent) ⊕ (Parent ⊕ Unit)

theorem frame_size : Fintype.card Stream = 128 ∧ Fintype.card Buffered = 129 := by
  simp [Stream,Buffered,Parent,Margins,Matrices,Fintype.card_sum,Fintype.card_prod,states_card]

noncomputable def address : Stream ≃ Fin 128 := Fintype.equivFinOfCardEq frame_size.1

theorem frame_read {α : Type} (state : Stream → α) (i : Stream) :
    (state ∘ address.symm) (address i) = state i := by simp

theorem buffered_impossible (f : Buffered → Fin 128) : ¬ Function.Injective f := by
  intro h
  have hn := Fintype.card_le_of_injective f h
  rw [frame_size.2,Fintype.card_fin] at hn
  omega

theorem control_width {n x : ℕ} (hx : x ≤ 128*(n+1)) :
    x.size ≤ Outer.width (n+6) := by
  have hn := Nat.lt_two_pow_self (n := n+1)
  have hb : x < 2^(n+1+7) := by
    rw [pow_add]
    omega
  refine (Nat.size_le.mpr hb).trans ?_
  unfold Outer.width
  nlinarith

theorem raw_projection {n g : ℕ} (hg : g ≤ n) {M : State × State → ℕ}
    (hm : M ∈ grid (State × State) g) (s : Finset (State × State)) :
    (∑ i ∈ s, M i).size ≤ Outer.width (n+6) := by
  apply control_width
  have h := candidate_sum hm s
  rw [Fintype.card_prod,states_card] at h
  omega

theorem formula (n : ℕ) :
    Meter.cap n = (Tables.Work.gridCap 6 n + (2*n*(n+1)^104 + (n+1)^26)) *
      (128^2 * (n+1) * (64 * (2*(n+6+2)^2+5)^2)) := by
  rw [Meter.cap,Path103.Work.readCap_formula]
  rfl

theorem table_cap {V : Type} (d : Expr V) :
    Outer.tableFees (leaves d) (Meter.fee d) ≤ (leaves d+1)^5 *
      ((Tables.Work.gridCap 6 (leaves d) +
        (2*leaves d*(leaves d+1)^104 + (leaves d+1)^26)) * Meter.recordFee (leaves d)) := by
  rw [← Path103.Work.readCap_formula,show 5 = 3+2 by rfl,pow_add,mul_assoc]
  exact Outer.tableFees_le (Meter.fee_le d)

end Path103.Five.BitsFrame
