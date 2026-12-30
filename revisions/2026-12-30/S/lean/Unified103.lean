import BitsTrace
import Witness103

/-! One graph and one supplied tree, two evaluations and two distinct tariffs.
The scratch frame counts local fields only. -/
namespace Path103.Full
open Geometry Tables Five Five.BitsCost Finset

theorem same_input {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : Expr V) (h : Supplied G d)
    (K B : ℕ) (hb : Fintype.card V ≤ B) :
    solve G d = some (runAll d) ∧
    (Outer.checked G d).1 = some (output d) ∧
    (∀ k u s c : ℕ, ((k,u,s),c) ∈ output d ↔
      k ≤ Fintype.card V ∧ u ≤ Fintype.card V ∧ s ≤ u ∧ c = unorderedCount G k u s) ∧
    padded d (leaves d) ≤ 8*(Fintype.card V+1)^35 ∧
    Meter.Poly (timeMax K) ∧ Meter.Poly spaceMax ∧
    front G d B + BitsTrace.work K d ≤ timeMax K B ∧ peak B d ≤ spaceMax B ∧
    Meter.Poly ioCap ∧ ioWork G d ≤ ioCap (Fintype.card V) := by
  obtain ⟨hl,ha⟩ := supplied_iff.mp h
  have hc := indexed_contract h
  have hn := Outer.order_eq hl ha
  have ht := indexed K h hb
  have hp : padded d (leaves d) ≤ 8*(Fintype.card V+1)^35 := by
    rw [← hn]
    exact padded_bound d
  exact ⟨hc.1.trans (congrArg some (output_eq d)),
    (Outer.checked_contract G (check_exact.mpr h)).1.trans (congrArg some (output_eq d).symm),
    hc.2.1, hp, ht.1, ht.2.1, BitsTrace.total h hb K, peak_bound d (hn.le.trans hb),
    io_poly, io_bound G d hl ha⟩

theorem row_fields :
    Fintype.card BitsAccess.Local + 1 + 1 = 12 ∧
    Fintype.card BitsAccess.Root + 1 = 5 := by
  rw [BitsAccess.arity.1,BitsAccess.arity.2]
  exact ⟨rfl,rfl⟩

theorem scratch :
    Fintype.card BitsFrame.Matrices = 72 ∧ Fintype.card BitsFrame.Parent = 14 ∧
    Fintype.card (Fin 4) = 4 ∧ Fintype.card BitsFrame.Margins = 12 ∧
    Fintype.card BitsFrame.Stream = 72 + 14 + 4 + 12 + 26 ∧
    Fintype.card BitsFrame.Buffered > Fintype.card BitsFrame.Stream := by
  rw [BitsFrame.frame_size.1,BitsFrame.frame_size.2]
  simp [BitsFrame.Matrices,BitsFrame.Parent,BitsFrame.Margins,
    Fintype.card_sum,Fintype.card_prod,states_card]

theorem projection {n g : ℕ} (hg : g ≤ n) {M : State × State → ℕ}
    (hm : M ∈ grid (State × State) g) (s : Finset (State × State)) :
    (∑ i ∈ s, M i) ≤ 36*n ∧ (∑ i ∈ s, M i).size + 1 ≤ Outer.word (n+6) := by
  have h := candidate_sum hm s
  rw [Fintype.card_prod,states_card] at h
  exact ⟨h.trans (Nat.mul_le_mul_left 36 hg),
    Nat.succ_le_succ (BitsFrame.raw_projection hg hm s)⟩

end Path103.Full
