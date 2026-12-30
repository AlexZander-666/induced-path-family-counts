import Refinement

/-! Sequential fixed-width representations of the actual five-state tables.
The row order is arbitrary. No order on vertex names or hash oracle is used. -/
namespace Path103.Five.BitsStore
open Finset Geometry Tables
variable {n a b : ℕ} {V : Type}
abbrev W (n : ℕ) := BitVec (Outer.width n)
def put (n x : ℕ) : W n := BitVec.ofNat _ x

theorem get_put {x : ℕ} (hx : x.size ≤ Outer.width n) : (put n x).toNat = x := by
  rw [put,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.size_le.mp hx)]

theorem count_fit {v h c : ℕ} (hv : v ≤ n) (hh : h ≤ n)
    (hc : c ≤ 2^(v*h)) : c.size ≤ Outer.width n := by
  have hm := Nat.mul_le_mul hv hh
  refine (Nat.size_le.mpr (bit_cap hc)).trans ?_
  unfold Outer.width
  nlinarith

abbrev HKey (n : ℕ) := ↥inner → W n
def hist (n : ℕ) (p : Hist) : HKey n := fun i => put n (part p i)
def unhist (a : ℕ) (k : HKey n) := restore a (fun i => (k i).toNat)
theorem unhist_hist {p : Hist} (ha : a ≤ n) (hp : p ∈ hs a) :
    unhist a (hist n p) = p := by
  obtain ⟨h,hx⟩ := mem_hs.mp hp
  unfold unhist
  refine Eq.trans (congrArg (restore a) (funext ?_)) (restore_spec h hx)
  intro i
  exact get_put (Outer.index_size (((mem_grid _).mp (mem_filter.mp h).1 i.val).trans ha))

abbrev LocalKey (n : ℕ) := (HKey n × HKey n) × W n × W n
def key (n : ℕ) (k : Key State) : LocalKey n :=
  ((hist n k.1.1,hist n k.1.2),put n k.2.1,put n k.2.2)
def unkey (a b : ℕ) (q : LocalKey n) : Key State :=
  ((unhist a q.1.1,unhist b q.1.2),q.2.1.toNat,q.2.2.toNat)

theorem key_ok (ha : a ≤ n) (hb : b ≤ n) {k : Key State} (hk : k ∈ domain a b n) :
    unkey a b (key n k) = k := by
  obtain ⟨hp,ht⟩ := mem_product.mp hk
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp
  obtain ⟨hu,hs⟩ := (square_mem _).mp (mem_filter.mp ht).1
  simp only [key,unkey,unhist_hist ha h₁,unhist_hist hb h₂,
    get_put (Outer.index_size hu),get_put (Outer.index_size hs)]

abbrev RKey (n : ℕ) := (W n × W n) × W n × W n
def rkey (n : ℕ) (k : (ℕ × ℕ) × Grade) : RKey n :=
  ((put n k.1.1,put n k.1.2),put n k.2.1,put n k.2.2)
def unrkey (q : RKey n) : (ℕ × ℕ) × Grade :=
  ((q.1.1.toNat,q.1.2.toNat),q.2.1.toNat,q.2.2.toNat)

theorem rkey_ok {z : ℕ × ℕ} {t : Grade} (hz : z ∈ types n) (ht : t ∈ triangle n) :
    unrkey (rkey n (z,t)) = (z,t) := by
  have h := types_iff.mp hz
  obtain ⟨hu,hs⟩ := (square_mem _).mp (mem_filter.mp ht).1
  simp only [rkey,unrkey,get_put (Outer.index_size hu),get_put (Outer.index_size hs),
    get_put (Outer.index_size (show z.1 ≤ n by omega)),
    get_put (Outer.index_size (show z.2 ≤ n by omega))]

section Scan
variable {K A : Type} [DecidableEq K] [DecidableEq A]
def pack (n : ℕ) (f : K → A) (r : K × ℕ) : A × W n := (f r.1,put n r.2)
def scan (q : A) : List (A × W n) → ℕ × ℕ
  | [] => (0,0)
  | r :: rs =>
    let s := scan q rs
    ((if r.1 = q then r.2.toNat else 0) + s.1,1+s.2)

theorem scan_spec (q : A) (rs : List (A × W n)) :
    scan q rs = ((rs.map fun r => if r.1 = q then r.2.toNat else 0).sum,rs.length) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [scan,ih,Nat.add_comm]

theorem scan_exact (C : Finset (K × ℕ)) (f : K → A) (g : A → K) (k : K)
    (hq : g (f k) = k)
    (hc : ∀ r ∈ C, g (f r.1) = r.1 ∧ r.2.size ≤ Outer.width n) :
    scan (f k) (C.toList.map (pack n f)) =
      ((∑ r ∈ C, if r.1 = k then r.2 else 0), C.card) := by
  rw [scan_spec,List.length_map,length_toList,List.map_map]
  have he := List.sum_toFinset (fun r : K × ℕ => if r.1 = k then r.2 else 0) C.nodup_toList
  rw [toList_toFinset] at he
  rw [he]
  refine congrArg (fun l : List ℕ => (l.sum,C.card)) (List.map_inj_left.mpr ?_)
  intro r hr
  obtain ⟨hi,hv⟩ := hc r (mem_toList.mp hr)
  have iff : f r.1 = f k ↔ r.1 = k :=
    ⟨fun h => hi.symm.trans ((congrArg g h).trans hq),congrArg f⟩
  simp only [Function.comp_apply,pack,iff,get_put hv]

def overwrite (q : A) (u : W n) (rs : List (A × W n)) :=
  rs.map fun r => (r.1,if r.1 = q then u else r.2)

theorem overwrite_exact (ks : List K) (f : K → A) (g : A → K) (v : K → ℕ)
    (k : K) (u : ℕ) (hq : g (f k) = k) (hc : ∀ r ∈ ks, g (f r) = r) :
    overwrite (f k) (put n u) (ks.map fun i => (f i,put n (v i))) =
    ks.map (fun i => (f i,put n (if i = k then u else v i))) := by
  rw [overwrite,List.map_map,List.map_inj_left]
  intro r hr
  have iff : f r = f k ↔ r = k :=
    ⟨fun h => (hc r hr).symm.trans ((congrArg g h).trans hq),congrArg f⟩
  simp only [Function.comp_apply,iff,apply_ite (put n)]
end Scan

theorem cache_rows (d : Expr V) (hd : leaves d ≤ n) (hab : a+b ≤ n)
    (r : Key State × ℕ) (hr : r ∈ eval a b n d) :
    unkey a b (key n r.1) = r.1 ∧ r.2.size ≤ Outer.width n := by
  have hc : ∃ T, eval a b n d = cache a b n T := by
    cases d <;> rw [eval] <;> exact ⟨_,rfl⟩
  obtain ⟨T,hT⟩ := hc
  rw [hT,cache] at hr
  obtain ⟨⟨⟨p,q⟩,t⟩,hk,rfl⟩ := mem_image.mp hr
  obtain ⟨h,ht⟩ := mem_product.mp hk
  obtain ⟨hp,hq⟩ := mem_product.mp h
  have hs := (mem_filter.mp ht).1
  have he := live_cache d a b n p hp q hq t hs
  rw [hT,read_eq,if_pos hk] at he
  refine ⟨key_ok (by omega) (by omega) hk,count_fit hd hab ?_⟩
  exact he.le.trans (live_bound d hp hq hs)

theorem cache_scan (d : Expr V) (hd : leaves d ≤ n) (hab : a+b ≤ n)
    {k : Key State} (hk : k ∈ domain a b n) :
    scan (key n k) ((eval a b n d).toList.map (pack n (key n))) =
      (readCell (eval a b n d) k.1.1 k.1.2 k.2,(eval a b n d).card) :=
  scan_exact _ _ (unkey a b) k (key_ok (by omega) (by omega) hk) (cache_rows d hd hab)

theorem bank_rows (d : Expr V) (r : ((ℕ × ℕ) × Grade) × ℕ) (hr : r ∈ bank d) :
    unrkey (rkey (leaves d) r.1) = r.1 ∧ r.2.size ≤ Outer.width (leaves d) := by
  rcases r with ⟨⟨z,t⟩,v⟩
  obtain ⟨hz,ht,rfl⟩ := (in_bank d z t v).mp hr
  have h := types_iff.mp hz
  refine ⟨rkey_ok hz ht,count_fit (le_refl (leaves d))
    (show z.1+z.2 ≤ leaves d by omega) ?_⟩
  have hp := Five.partial_root d (mem_filter.mp ht).1
    (Subset.refl (accepted z.1 ×ˢ accepted z.2))
  rw [sum_product] at hp
  exact hp

theorem bank_scan (d : Expr V) {z : ℕ × ℕ} {t : Grade}
    (hz : z ∈ types (leaves d)) (ht : t ∈ triangle (leaves d)) :
    scan (rkey (leaves d) (z,t)) ((bank d).toList.map (pack (leaves d) (rkey (leaves d)))) =
      (lookup (bank d) z t,(bank d).card) :=
  scan_exact _ _ unrkey (z,t) (rkey_ok hz ht) (bank_rows d)

end Path103.Five.BitsStore
