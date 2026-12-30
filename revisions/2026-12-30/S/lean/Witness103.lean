import Build103
namespace Path103.Tree
open Geometry Finset Five Five.Binary
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {X : Finset V} {a b : V}

/-- Shortest length, without selecting a numerical default for disconnected pairs. -/
def Minimum (G : SimpleGraph V) (P : V → Prop) (a b : V) (n : ℕ) :=
  Steps G P a b n ∧ ∀ m, Steps G P a b m → n ≤ m

theorem ambient {k : ℕ} (p : Steps G (· ∈ X) a b k) : Steps G (fun _ => True) a b k := by
  induction p with
  | start => exact .start trivial
  | next _ e _ ih => exact .next ih e trivial

theorem distances : DH G ↔ ∀ X : Finset V, Conn G X → ∀ a ∈ X, ∀ b ∈ X,
    ∃ n, Minimum G (· ∈ X) a b n ∧ Minimum G (fun _ => True) a b n := by
  constructor
  · intro dh X co a ha b hb
    have can : ∃ n, Steps G (· ∈ X) a b n := by
      refine co (fun z => ∃ n, Steps G (· ∈ X) a z n) ?_ a ha ⟨0,.start ha⟩ b hb
      rintro x _ y hy e ⟨n,p⟩
      exact ⟨n+1,.next p e hy⟩
    have p := Nat.find_spec can
    refine ⟨Nat.find can,⟨p,fun _ q => Nat.find_min' can q⟩,ambient p,?_⟩
    intro m q
    obtain ⟨k,le,u⟩ := dh X co a ha b hb m q
    exact (Nat.find_min' can u).trans le
  · intro eq X co a ha b hb m q
    obtain ⟨n,p,w⟩ := eq X co a ha b hb
    exact ⟨n,w.2 m q,p.1⟩

/-- The first tree encodes the labelled star centred at 0. -/
theorem order_control :
    let G := graph (n := 3) (fun i _ => decide (i = 0))
    Expr.checkInput G (.node .J (.node .A (.leaf 0) (.leaf 1)) (.leaf 2)) = true ∧
    Expr.checkInput G (.node .J (.node .A (.leaf 1) (.leaf 0)) (.leaf 2)) = false := by
  decide

/-- The 0,1,2,3 arc of C5 is induced, yet 0,4,3 is shorter. -/
def pentagon := graph (n := 5) (fun i j => decide ((i.val + 1) % 5 = j.val))

theorem shortcut_control :
    (∀ i j : Fin 4, pentagon.Adj i.castSucc j.castSucc ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
    Steps pentagon (fun _ => True) 0 3 2 ∧ ¬DH pentagon := by
  have e01 : pentagon.Adj 0 1 := by unfold pentagon; decide
  have e12 : pentagon.Adj 1 2 := by unfold pentagon; decide
  have e23 : pentagon.Adj 2 3 := by unfold pentagon; decide
  have e04 : pentagon.Adj 0 4 := by unfold pentagon; decide
  have e34 : pentagon.Adj 3 4 := by unfold pentagon; decide
  refine ⟨by unfold pentagon; decide,.next (.next (.start trivial) e04 trivial) e34.symm trivial,?_⟩
  intro dh
  have co := extend (extend (extend (single pentagon 0) (mem_singleton_self _) e01)
    (by simp only [mem_insert, true_or])  e12) (by simp only [mem_insert, true_or])  e23
  have no : ¬pentagon.Adj 0 3 := by unfold pentagon; decide
  obtain ⟨w,hw,ew,fw⟩ := inside dh co (by simp only [mem_insert, mem_singleton]; tauto : (0 : Fin 5) ∈ _) (by simp only [mem_insert, true_or]) 
    (by decide) no e04 e34
  have impossible : ∀ i ∈ ({3,2,1,0} : Finset (Fin 5)), ¬(pentagon.Adj 0 i ∧ pentagon.Adj 3 i) :=
    by unfold pentagon; decide
  simp only [mem_insert,mem_singleton] at hw
  exact impossible w (by simpa only [mem_insert,mem_singleton] using hw) ⟨ew,fw⟩
end Path103.Tree
