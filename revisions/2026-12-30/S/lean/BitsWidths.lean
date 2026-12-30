import BitsStore
import BitsFrame
namespace Path103.Five.BitsWidths
open Geometry Tables Finset State
variable {V : Type} {a b n : ℕ} {o : Op}

theorem fill_le {m : ℕ} {f : Hist} (hm : m ≤ n) (hf : ∀ i, f i ≤ n) (i : State) :
    fill m f i ≤ n := by
  unfold fill
  split
  · exact (Nat.sub_le _ _).trans hm
  · exact hf i

theorem trial_raw (ha : a ≤ n) {z : Trial o} (hz : z ∈ paperTrials o a n) :
    make o z ∈ grid (State × State) n := by
  obtain ⟨hrc,hw⟩ := mem_product.mp hz
  obtain ⟨hr,hc⟩ := mem_product.mp hrc
  have r (i : State) := ((mem_grid _).mp (mem_filter.mp (mem_hs.mp hr).1).1 i).trans ha
  have c (i : State) := ((mem_grid _).mp (mem_filter.mp (mem_hs.mp hc).1).1 i).trans ha
  apply (mem_grid _).mpr
  intro x
  unfold make completeM
  apply fill_le (c x.2)
  intro i
  apply fill_le (r i)
  intro j
  unfold interior
  split
  · exact c _
  · split
    · exact (mem_grid _).mp hw _
    · exact Nat.zero_le _

theorem pair_weight {M H : Mat} (hm : M ∈ mats o a) (hh : H ∈ mats o b) :
    weight5 o M * weight5 o H ≤ 2^(a*a+b*b) := by
  have hp := mem_hs.mp (project_live hm).2.2
  have hq := mem_hs.mp (project_live hh).2.2
  rw [weight5,weight5,hf_eq hp.2,hf_eq hq.2,mf_eq (mem_mats.mp hm).2,
    mf_eq (mem_mats.mp hh).2]
  exact two_factors hp.1 hq.1 M H

theorem weighted_product {v w x y : ℕ} (hv : v ≤ n) (hab : a+b ≤ n)
    (hw : w ≤ 2^(a*a+b*b)) (hx : x ≤ 2^(y*(a+b))) (hy : y ≤ v) :
    (w*x).size ≤ Outer.width n := by
  have h := Nat.mul_le_mul hw hx
  rw [← pow_add] at h
  have h₁ := Nat.mul_le_mul hab hab
  have h₂ := Nat.mul_le_mul (hy.trans hv) hab
  refine (Nat.size_le.mpr (bit_cap h)).trans ?_
  unfold Outer.width
  nlinarith

theorem merge_product {l r : Expr V} {M H : Mat} {s : Grade × Grade}
    (hd : leaves l + leaves r ≤ n) (hab : a+b ≤ n)
    (hm : M ∈ mats o a) (hh : H ∈ mats o b) (hs : s ∈ grades n) :
    let x := child (readCell (eval a b n l)) (readCell (eval a b n r)) M H s
    x ≤ 2^((leaves l + leaves r)*(a+b)) ∧
    (weight5 o M * weight5 o H * x).size ≤ Outer.width n := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp hs
  have hL := (mem_filter.mp h₁).1
  have hR := (mem_filter.mp h₂).1
  have p := project_live hm
  have q := project_live hh
  have hc : child (readCell (eval a b n l)) (readCell (eval a b n r)) M H s
      ≤ 2^((leaves l + leaves r)*(a+b)) := by
    rw [child,live_cache l a b n _ p.1 _ q.1 _ hL,
      live_cache r a b n _ p.2.1 _ q.2.1 _ hR,add_mul,pow_add]
    exact Nat.mul_le_mul (live_bound l p.1 q.1 hL) (live_bound r p.2.1 q.2.1 hR)
  exact ⟨hc,weighted_product hd hab (pair_weight hm hh) hc le_rfl⟩

theorem signed_fit [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : Expr V} (h : Supplied G d) {k u s : ℕ} (hk : k ≤ Fintype.card V)
    (hu : u ≤ Fintype.card V) (hs : s ≤ u) {A : Finset (ℕ × ℕ)} (hA : A ⊆ types k) :
    (signed (bank d) k u s A).natAbs.size ≤ Outer.width (Fintype.card V) := by
  refine (Nat.size_le.mpr (partial_signed h hk hu hs hA).2).trans ?_
  unfold Outer.width
  nlinarith

namespace Names
open Binary
theorem name_length (w : Bits) : (putName w).length = 2*w.length+1 := by
  induction w with
  | nil => rfl
  | cons h t ih => simp only [putName,List.length_cons,ih]; omega

theorem in_vector {α : Type} (f : α → Bits) (v : Fin n → α) (i : Fin n) :
    (f (v i)).length ≤ (putVec f n v).length := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [putVec,List.length_append]
    cases i using Fin.cases with
    | zero => exact Nat.le_add_right _ _
    | succ j => exact (ih (fun t => v t.succ) j).trans (Nat.le_add_left _ _)

theorem name_bits (v : Fin n → Bits) (A : Matrix n) (d : Expr (Fin n)) (i : Fin n) :
    2*(v i).length+1 ≤ (Binary.encode v A d).length := by
  have h := in_vector putName v i
  rw [name_length] at h
  simp only [Binary.encode,List.length_append]
  omega

def compare : Bits → Bits → Bool × ℕ
  | [],[] => (true,1)
  | [],_::_ | _::_,[] => (false,1)
  | b::x,c::y =>
    let t := compare x y
    (decide (b=c) && t.1,t.2+1)

theorem compare_spec (x y : Bits) :
    ((compare x y).1 = true ↔ x = y) ∧ (compare x y).2 ≤ x.length+1 := by
  induction x generalizing y with
  | nil => cases y <;> simp [compare]
  | cons b x ih =>
    cases y with
    | nil => simp [compare]
    | cons c y =>
      simp only [compare,Bool.and_eq_true,decide_eq_true_eq,(ih y).1,
        List.cons.injEq,List.length_cons]
      exact ⟨trivial,Nat.succ_le_succ (ih y).2⟩
end Names
end Path103.Five.BitsWidths
