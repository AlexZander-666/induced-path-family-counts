import OuterLoops

/-! Explicit polynomial budget for the non-table part of the complete output grid.
Table fees are kept as a separate additive term for composition. -/
namespace Path103.Outer
open Geometry Finset

variable {V : Type}

/-- Closed polynomial expressions. No optimizing assumption about reusing coefficients
or count tables across cells is used. -/
def perShape (n : ℕ) :=
  8 * ((4*n + 5*(n+1)^3 + 12) + 2*(2*n) + 6) * unitFee n

def perCell (n : ℕ) :=
  (n+1)^2 * perShape n +
    ((12*(n+1)^2 + 4*(n+1) + 1) + 4*n + 8) * unitFee n + 4*word n

def startBound (n : ℕ) :=
  (2*n + 16*((n+1)^3 + (n+1)^2 + n + 1) + 16*((n+1)^3)^2) * unitFee n

def nonTable (n : ℕ) := startBound n + (n+1)^3 * perCell n

theorem sum_budget {ι : Type} {S : Finset ι} {f : ι → ℕ} {M W : ℕ}
    (h : S.card ≤ M) (hw : ∀ i ∈ S, f i ≤ W) :
    ∑ i ∈ S, f i ≤ M*W := by
  have he := sum_le_card_nsmul S f W hw
  rw [smul_eq_mul] at he
  exact he.trans (Nat.mul_le_mul_right W h)

theorem setup_le (t : Expr V) : setup t ≤ startBound (leaves t) := by
  have hv := visits_eq t
  have hk := Nat.pow_le_pow_left (keys_card_le (leaves t)) 2
  unfold setup startBound
  dsimp only
  rw [box_card, square_card]
  apply Nat.mul_le_mul_right
  omega

theorem termTrace_le {t : Expr V} {c : Cell} (hc : c ∈ outputKeys (leaves t))
    {z : Shape} (hz : z ∈ types c.1) :
    (termTrace t c z).2 ≤ perShape (leaves t) := by
  have hv := visits_eq t
  have hk := (output_mem.mp hc).1
  have ht := types_le hz
  have h := coefficient_steps (a := z.1) (b := z.2) hk (by omega)
  unfold termTrace perShape
  dsimp only
  apply Nat.mul_le_mul_right
  omega

theorem traceSum_le {t : Expr V} {c : Cell} (hc : c ∈ outputKeys (leaves t)) :
    (traceSum t c (types c.1)).2 ≤ (leaves t+1)^2 * perShape (leaves t) := by
  have hk := (output_mem.mp hc).1
  rw [traceSum, Prod.snd_sum]
  exact sum_budget ((shapes_card_le _).trans
    (Nat.pow_le_pow_left (Nat.succ_le_succ hk) 2)) (fun _ hz ↦ termTrace_le hc hz)

theorem keyscan_le {k n : ℕ} (hk : k ≤ n) :
    shapeScan k ≤ 12*(n+1)^2 + 4*(n+1) + 1 := by
  rw [shapeScan, square_card]
  have hs : (k+1)^2 ≤ (n+1)^2 := Nat.pow_le_pow_left (Nat.succ_le_succ hk) 2
  omega

section Legal
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t : Expr V}
    (h : Expr.Legal G t) (all : ∀ x, x ∈ t.vertices)
include h all

theorem record_le {c : Cell} (hc : c ∈ outputKeys (leaves t)) :
    recordBits c (runCell t c.1 c.2.1 c.2.2) ≤ 4 * word (leaves t) := by
  obtain ⟨hk,hu,hs⟩ := output_mem.mp hc
  have h₁ := index_size hk
  have h₂ := index_size hu
  have h₃ := index_size (hs.trans hu)
  have h₄ := output_size h all hc
  unfold recordBits word
  omega

theorem cellTrace_le {c : Cell} (hc : c ∈ outputKeys (leaves t)) :
    (cellTrace t c).2 ≤ perCell (leaves t) := by
  have hk := (output_mem.mp hc).1
  have hscan := keyscan_le hk
  simp only [cellTrace, traceSum_eq, fact_spec, quotient_eq, perCell]
  refine Nat.add_le_add (Nat.add_le_add (traceSum_le hc) ?_) (record_le h all hc)
  apply Nat.mul_le_mul_right
  omega

/-- Budget for the second projection of the same program whose first projection
is definitionally tied to the full output set by program_eq. -/
theorem nonTable_bound : (program t).2 ≤ nonTable (leaves t) := by
  rw [program_cost, nonTable]
  exact Nat.add_le_add (setup_le t)
    (sum_budget (keys_card_le _) (fun _ hc ↦ cellTrace_le h all hc))

theorem output_bits :
    ∑ r ∈ runAll t, recordBits r.1 r.2 ≤ (leaves t+1)^3 * (4*word (leaves t)) := by
  rw [runAll, sum_image (fun _ _ _ _ e ↦ congrArg Prod.fst e)]
  exact sum_budget (keys_card_le _) (fun _ hc ↦ record_le h all hc)

theorem outer_contract :
    ((program t).1 = runAll t) ∧
    (program t).2 ≤ nonTable (Fintype.card V) ∧
    (∀ c ∈ outputKeys (Fintype.card V), ∀ A ⊆ types c.1,
      (traceSum t c A).1.natAbs.size ≤ width (Fintype.card V)) ∧
    (∀ c ∈ outputKeys (Fintype.card V), ∀ z ∈ types c.1,
      (value t c z).size ≤ width (Fintype.card V) ∧
      (termTrace t c z).1.natAbs.size ≤ width (Fintype.card V)) := by
  rw [← order_eq h all]
  refine ⟨program_eq _, nonTable_bound h all, ?_, ?_⟩
  · intro c hc A hA
    rw [traceSum_eq]
    exact subtotal_size h all hc hA
  · intro c hc z hz
    refine ⟨value_size h all hc hz, ?_⟩
    simp only [termTrace, coefficient_eq]
    exact term_size h all hc hz

end Legal

/-- This interface keeps each internal table charge explicit, once per call. -/
def tableFees (n : ℕ) (fee : Cell → Shape → ℕ) :=
  ∑ c ∈ outputKeys n, ∑ z ∈ types c.1, fee c z

theorem tableFees_le {n M : ℕ} {fee : Cell → Shape → ℕ}
    (hfee : ∀ c ∈ outputKeys n, ∀ z ∈ types c.1, fee c z ≤ M) :
    tableFees n fee ≤ (n+1)^3 * ((n+1)^2 * M) := by
  apply sum_budget (keys_card_le _)
  intro c hc
  have hk := (output_mem.mp hc).1
  exact sum_budget ((shapes_card_le _).trans
    (Nat.pow_le_pow_left (Nat.succ_le_succ hk) 2)) (hfee c hc)

theorem full_bound [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t : Expr V}
    (h : Expr.Legal G t) (all : ∀ x, x ∈ t.vertices)
    {M : ℕ} {fee : Cell → Shape → ℕ}
    (hfee : ∀ c ∈ outputKeys (leaves t), ∀ z ∈ types c.1, fee c z ≤ M) :
    (program t).2 + tableFees (leaves t) fee ≤
      nonTable (leaves t) + (leaves t+1)^3 * ((leaves t+1)^2 * M) :=
  Nat.add_le_add (nonTable_bound h all) (tableFees_le hfee)

end Path103.Outer
#print axioms Path103.Outer.outer_contract
#print axioms Path103.Outer.output_bits
#print axioms Path103.Outer.full_bound
