import BitsStore
namespace Path103.Five.BitsStore
open Geometry Tables Finset
variable {V : Type} {l r : Expr V} {o : Op} {a b n : ℕ}

def partialTable (o : Op) (a b n : ℕ) (l r : Expr V) (U : Finset (Step o)) (k : Key State) :=
  ∑ z ∈ U, increment o (readCell (eval a b n l)) (readCell (eval a b n r)) z k.1.1 k.1.2 k.2

def imageTape (n : ℕ) (order : List (Key State)) (v : Key State → ℕ) :=
  order.map fun i => (key n i,put n (v i))

theorem intermediate (hd : leaves l + leaves r ≤ n) (hab : a+b ≤ n)
    {U : Finset (Step o)} (hU : U ⊆ steps o a b n) {k : Key State} (hk : k ∈ domain a b n) :
    (put n (partialTable o a b n l r U k)).toNat = partialTable o a b n l r U k := by
  obtain ⟨hp,ht⟩ := mem_product.mp hk
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp
  exact get_put (count_fit hd hab (partial_forward l r h₁ h₂ (mem_filter.mp ht).1 hU))

open scoped Classical in
theorem one_write (l r : Expr V) (hab : a+b ≤ n) (U : Finset (Step o))
    (z : Step o) (hz : z ∉ U) (k : Key State) (hk : k ∈ domain a b n)
    (order : List (Key State)) (ho : ∀ i ∈ order, i ∈ domain a b n)
    (he : target o (make o z.1) (make o z.2.1) z.2.2 = k) :
    overwrite (key n k) (put n (partialTable o a b n l r (insert z U) k))
      (imageTape n order (partialTable o a b n l r U)) =
        imageTape n order (partialTable o a b n l r (insert z U)) := by
  have ha : a ≤ n := by omega
  have hb : b ≤ n := by omega
  unfold imageTape
  rw [overwrite_exact _ _ (unkey a b) _ _ _ (key_ok ha hb hk)
    (fun _ hi => key_ok ha hb (ho _ hi)),List.map_inj_left]
  intro i _
  by_cases hi : i = k
  · rw [if_pos hi,hi]
  rw [if_neg hi]
  have hne : target o (make o z.1) (make o z.2.1) z.2.2 ≠ ((i.1.1,i.1.2),i.2) := by
    rw [he]
    exact Ne.symm hi
  simp only [partialTable,sum_insert hz,increment,push]
  split <;> simp [hne]

theorem complete (o : Op) (a b n : ℕ) (l r : Expr V) (k : Key State) :
    partialTable o a b n l r (steps o a b n) k =
    forward o a b n (readCell (eval a b n l)) (readCell (eval a b n r)) k.1.1 k.1.2 k.2 := by
  simp only [partialTable,← sum_apply,stream]

end Path103.Five.BitsStore
