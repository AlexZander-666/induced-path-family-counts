import BitsStream
import BitsContract
/-! Serial equality on all key bits, with an explicit row sweep.
The order of the bit positions can be any fixed complete list. -/
namespace Path103.Five.BitsAccess
open BitsStore BitsCost Geometry Tables Finset
variable {V A I : Type} {a b n : ℕ}

abbrev Local := (Bool × ↥inner) ⊕ Bool
abbrev Root := Bool × Bool

def fields (q : LocalKey n) : Local → W n
  | .inl (false,i) => q.1.1 i
  | .inl (true,i) => q.1.2 i
  | .inr false => q.2.1
  | .inr true => q.2.2

def roots (q : RKey n) : Root → W n
  | (false,false) => q.1.1
  | (false,true) => q.1.2
  | (true,false) => q.2.1
  | (true,true) => q.2.2

theorem field_inj : Function.Injective (fields (n := n)) := by
  intro p q h
  exact Prod.ext (Prod.ext (funext fun i => congrFun h (.inl (false,i)))
    (funext fun i => congrFun h (.inl (true,i))))
    (Prod.ext (congrFun h (.inr false)) (congrFun h (.inr true)))

theorem root_inj : Function.Injective (roots (n := n)) := by
  intro p q h
  exact Prod.ext (Prod.ext (congrFun h (false,false)) (congrFun h (false,true)))
    (Prod.ext (congrFun h (true,false)) (congrFun h (true,true)))

theorem arity : Fintype.card Local = 10 ∧ Fintype.card Root = 4 := by
  simp [Local,Root,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,dims.2.1]

abbrev Pos (I : Type) (n : ℕ) := I × Fin (Outer.width n)
def eqBits (f : A → I → W n) (x y : A) : List (Pos I n) → Bool × ℕ
  | [] => (true,0)
  | (i,j)::l =>
    let s := eqBits f x y l
    (decide ((f x i).getLsbD j.val = (f y i).getLsbD j.val) && s.1,s.2+1)

theorem eqBits_spec (f : A → I → W n) (x y : A) (l : List (Pos I n)) :
    ((eqBits f x y l).1 = true ↔
      ∀ p ∈ l, (f x p.1).getLsbD p.2.val = (f y p.1).getLsbD p.2.val) ∧
    (eqBits f x y l).2 = l.length := by
  induction l with
  | nil => simp [eqBits]
  | cons p l ih =>
    rcases p with ⟨i,j⟩
    simp [eqBits,ih.1,ih.2]

theorem exact_bits {f : A → I → W n} (hf : Function.Injective f) (x y : A)
    (l : List (Pos I n)) (hl : ∀ p, p ∈ l) :
    ((eqBits f x y l).1 = true ↔ x = y) := by
  rw [(eqBits_spec f x y l).1]
  constructor
  · intro h
    exact hf (funext fun i => BitVec.eq_of_getLsbD_eq fun j hj =>
      h (i,⟨j,hj⟩) (hl _))
  · rintro rfl p _
    rfl

def sweep (f : A → I → W n) (q : A) (l : List (Pos I n)) : List (A × W n) → ℕ × ℕ
  | [] => (0,0)
  | r::rs =>
    let b := eqBits f r.1 q l
    let s := sweep f q l rs
    ((if b.1 then r.2.toNat else 0)+s.1,(b.2+Outer.width n)+s.2)

theorem sweep_spec [DecidableEq A] {f : A → I → W n} (hf : Function.Injective f) (q : A)
    (l : List (Pos I n)) (hl : ∀ p, p ∈ l) (rs : List (A × W n)) :
    sweep f q l rs = ((scan q rs).1,rs.length*(l.length + Outer.width n)) := by
  induction rs with
  | nil => simp [sweep,scan]
  | cons r rs ih =>
    simp only [sweep,scan,exact_bits hf _ _ l hl,(eqBits_spec _ _ _ _).2,ih,
      List.length_cons,Nat.succ_mul]
    rw [Nat.add_comm (l.length + Outer.width n)]

theorem local_read (d : Expr V) (hd : leaves d ≤ n) (hab : a+b ≤ n)
    {k : Key State} (hk : k ∈ domain a b n) :
    sweep fields (key n k) univ.toList ((eval a b n d).toList.map (pack n (key n))) =
      (readCell (eval a b n d) k.1.1 k.1.2 k.2, (eval a b n d).card*(11*Outer.width n)) := by
  rw [sweep_spec field_inj _ _ (by simp),cache_scan d hd hab hk]
  simp only [List.length_map,length_toList,card_univ,Pos,Fintype.card_prod,arity.1,Fintype.card_fin]
  rw [show 10*Outer.width n + Outer.width n = 11*Outer.width n by omega]

theorem root_read (d : Expr V) {z : ℕ × ℕ} {t : Grade}
    (hz : z ∈ types (leaves d)) (ht : t ∈ triangle (leaves d)) :
    sweep roots (rkey (leaves d) (z,t)) univ.toList
      ((bank d).toList.map (pack (leaves d) (rkey (leaves d)))) =
      (lookup (bank d) z t, (bank d).card*(5*Outer.width (leaves d))) := by
  rw [sweep_spec root_inj _ _ (by simp),bank_scan d hz ht]
  simp only [List.length_map,length_toList,card_univ,Pos,Fintype.card_prod,arity.2,Fintype.card_fin]
  rw [show 4*Outer.width (leaves d) + Outer.width (leaves d) = 5*Outer.width (leaves d) by omega]

/-- Include node tags when both complete scans are charged to a single visit.
All nodes, all saved roots, comparisons and an arithmetic tariff fit the envelope. -/
theorem scan_budget {s r : ℕ} (hs : s ≤ 2*(n+1)^11) (hr : r ≤ (n+1)^4) (K : ℕ) :
    (s * (12*Outer.width n) + r * (5*Outer.width n)) + Outer.unitFee (n+6)
      ≤ tick K (capacity n) n := by
  have hw : Outer.width n ≤ Outer.unitFee (n+6) := by
    refine le_trans ?_ (Outer.tariff (n+6)).2.2.2
    apply Nat.le_succ_of_le
    exact Nat.add_le_add (Nat.mul_le_mul_left 2
      (Nat.pow_le_pow_left (show n+2 ≤ n+6+2 by omega) 2)) le_rfl
  have hc : 12*s+5*r ≤ capacity n := by
    unfold capacity words
    omega
  have hm := Nat.mul_le_mul hc hw
  have ht := Nat.mul_le_mul_right (Outer.unitFee (n+6))
    (Nat.le_mul_of_pos_left (capacity n+1) (Nat.succ_pos K))
  refine le_trans ?_ ht
  have h₁ := Nat.add_le_add_right hm (Outer.unitFee (n+6))
  rw [Nat.succ_mul (capacity n),show s * (12*Outer.width n) + r * (5*Outer.width n) =
      (12*s+5*r)*Outer.width n by ring]
  exact h₁

end Path103.Five.BitsAccess
