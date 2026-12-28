import OuterInput
import Mathlib.Data.Nat.Bitwise

/-! Fixed-length binary records for the labelled output. No separate delimiter
is needed because all four fields have the same width, determined by n. -/
namespace Path103.Outer
open Geometry Finset

abbrev Record := Cell × ℕ

def digits (w x : ℕ) : List Bool :=
  List.ofFn (fun i : Fin w ↦ x.testBit i.val)

theorem digits_inj {x y w : ℕ} (hx : x.size ≤ w) (hy : y.size ≤ w)
    (he : digits w x = digits w y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < w
  · exact congrFun (List.ofFn_injective he) ⟨i,hi⟩
  · have hwi := Nat.le_of_not_gt hi
    rw [Nat.testBit_eq_false_of_lt (Nat.size_le.mp (hx.trans hwi)),
      Nat.testBit_eq_false_of_lt (Nat.size_le.mp (hy.trans hwi))]

def packet (n : ℕ) (r : Record) :=
  digits (width n) r.1.1 ++ (digits (width n) r.1.2.1 ++
    (digits (width n) r.1.2.2 ++ digits (width n) r.2))

theorem packet_length (n : ℕ) (r : Record) : (packet n r).length = 4*width n := by
  simp only [packet, digits, List.length_append, List.length_ofFn]
  omega

def Fits (n : ℕ) (r : Record) :=
  r.1.1.size ≤ width n ∧ r.1.2.1.size ≤ width n ∧
    r.1.2.2.size ≤ width n ∧ r.2.size ≤ width n

theorem packet_inj {n : ℕ} {r s : Record} (hr : Fits n r) (hs : Fits n s)
    (he : packet n r = packet n s) : r = s := by
  unfold packet at he
  obtain ⟨h₁,e₁⟩ := List.append_inj he (by simp [digits])
  obtain ⟨h₂,e₂⟩ := List.append_inj e₁ (by simp [digits])
  obtain ⟨h₃,h₄⟩ := List.append_inj e₂ (by simp [digits])
  exact Prod.ext (Prod.ext (digits_inj hr.1 hs.1 h₁)
    (Prod.ext (digits_inj hr.2.1 hs.2.1 h₂) (digits_inj hr.2.2.1 hs.2.2.1 h₃)))
    (digits_inj hr.2.2.2 hs.2.2.2 h₄)

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t : Expr V}
    (h : Expr.Legal G t) (all : ∀ x, x ∈ t.vertices)
include h all

theorem fits_output {r : Record} (hr : r ∈ runAll t) : Fits (leaves t) r := by
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hr
  obtain ⟨hk,hu,hs⟩ := output_mem.mp hc
  exact ⟨index_size hk, index_size hu, index_size (hs.trans hu), output_size h all hc⟩

theorem packet_bits :
    2 * (∑ p ∈ (runAll t).image (packet (leaves t)), p.length) =
      (leaves t+1)^2 * (leaves t+2) * (4*width (leaves t)) := by
  rw [sum_image (fun _ hr _ hs ↦ packet_inj (fits_output h all hr) (fits_output h all hs))]
  simp only [packet_length, sum_const, smul_eq_mul, ← mul_assoc, output_card]

omit h all [Fintype V] [DecidableEq V] in
/-- Optional padding charge in addition to the unpadded payload already billed.
Bound the calls to testBit by a quadratic scan even with a linear-access representation. -/
theorem packet_write :
    ∑ r ∈ runAll t, (packet (leaves t) r).length * unitFee (leaves t) ≤
      (leaves t+1)^3 * (4*width (leaves t)*unitFee (leaves t)) := by
  have hc : (runAll t).card ≤ (leaves t+1)^3 := card_image_le.trans (keys_card_le _)
  refine sum_budget hc ?_
  intro r _
  rw [packet_length]

omit h all in
theorem checked_with_output [DecidableRel G.Adj] (ok : Expr.checkInput G t) :
    (checked G t).2 +
      (∑ r ∈ runAll t, (packet (leaves t) r).length * unitFee (leaves t)) ≤
        inputBound (leaves t) + nonTable (leaves t) +
          (leaves t+1)^3 * (4*width (leaves t)*unitFee (leaves t)) := by
  obtain ⟨hl,ha⟩ := (Expr.checkInput_iff G t).mp ok
  have hb := (checked_contract G ok).2
  rw [← order_eq hl ha] at hb
  exact Nat.add_le_add hb (packet_write (t := t))

end Path103.Outer
#print axioms Path103.Outer.packet_inj
#print axioms Path103.Outer.packet_bits
#print axioms Path103.Outer.checked_with_output
