import Forward
namespace Path103.Five
open Finset Geometry State Tables
variable {V : Type} {a b n : ℕ} {p q : Hist} {t : Grade}

def ok (i : State) := decide (accept i)
def accepted (a : ℕ) := (hs a).filter fun p => project ok p = multiplicity (allTrue a)

theorem accepted_eq (a : ℕ) :
    accepted a = Tables.feasible a finalState (multiplicity (allTrue a)) := by
  ext p
  have ht : multiplicity (allTrue a) false = 0 := by
    simp [multiplicity,allTrue]
  constructor
  · intro hp
    obtain ⟨h,he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_hs.mp h).1).1,he⟩
  · intro hp
    have he := (mem_filter.mp hp).2
    have hz : project finalState p false = 0 := (congrFun he false).trans ht
    exact mem_filter.mpr ⟨mem_hs.mpr
      ⟨feasible_hist ((histograms_iff _).mpr ⟨allTrue a,rfl⟩) hp,
       fibre_zero hz (show finalState X = false by decide)⟩,he⟩

theorem acceptance (hp : p ∈ hs a) :
    p ∈ accepted a ↔ ∀ i, p i ≠ 0 → i = S ∨ i = P ∨ i = F := by
  obtain ⟨f,rfl⟩ := (histograms_iff _).mp (mem_hs.mp hp).1
  have char (i : State) : ok i = true ↔ i = S ∨ i = P ∨ i = F := by cases i <;> decide
  rw [accepted,mem_filter,and_iff_right hp,project_hist]
  constructor
  · intro h i hn
    obtain ⟨⟨j,hj⟩⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hn)
    obtain ⟨e,he⟩ := perm_of_hist h
    exact (char i).mp (hj ▸ (show ok (f j) = true from congrFun he j))
  · intro h
    exact congrArg multiplicity (show ok ∘ f = allTrue a from funext fun j =>
      (char _).mpr (h _ (Fintype.card_pos_iff.mpr ⟨⟨j,rfl⟩⟩).ne'))

def root (a b : ℕ) (C : Cache State) (t : Grade) :=
  ∑ p ∈ accepted a, ∑ q ∈ accepted b,
    (a.factorial / hf p) * (b.factorial / hf q) * readCell C p q t

theorem root_eq (d : Expr V) (a b : ℕ) (ht : t ∈ square n) :
    root a b (eval a b n d) t = (compile d).count a b n finalState t := by
  rw [root,Code.count,gridRoot,← accepted_eq,← accepted_eq]
  refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
  have h := (mem_filter.mp hp).1
  have g := (mem_filter.mp hq).1
  rw [hf_eq (mem_hs.mp h).2,hf_eq (mem_hs.mp g).2,live_cache d a b n p h q g t ht]
  rfl

def bank (d : Expr V) :=
  (types (leaves d)).biUnion fun ab =>
    let C := eval ab.1 ab.2 (leaves d) d
    (triangle (leaves d)).image fun t => ((ab,t),root ab.1 ab.2 C t)

abbrev Roots := Finset (((ℕ × ℕ) × Grade) × ℕ)

theorem in_bank (d : Expr V) (z : ℕ × ℕ) (t : Grade) (v : ℕ) :
    ((z,t),v) ∈ bank d ↔ z ∈ types (leaves d) ∧ t ∈ triangle (leaves d) ∧
      v = root z.1 z.2 (eval z.1 z.2 (leaves d) d) t := by
  constructor
  · intro h
    obtain ⟨w,hw,hwv⟩ := mem_biUnion.mp h
    obtain ⟨s,hs,he⟩ := mem_image.mp hwv
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := (show (w = z ∧ s = t) ∧ _ from
      ⟨Prod.mk.inj (Prod.mk.inj he).1,(Prod.mk.inj he).2⟩)
    exact ⟨hw,hs,rfl⟩
  · rintro ⟨hz,ht,rfl⟩
    exact mem_biUnion.mpr ⟨z,hz,mem_image.mpr ⟨t,ht,rfl⟩⟩

def lookup (B : Roots) (z : ℕ × ℕ) (t : Grade) :=
  ∑ row ∈ B, if row.1 = (z,t) then row.2 else 0

theorem lookup_eq (d : Expr V) {z : ℕ × ℕ} (hz : z ∈ types (leaves d))
    (ht : t ∈ triangle (leaves d)) :
    lookup (bank d) z t = (compile d).count z.1 z.2 (leaves d) finalState t := by
  let v := root z.1 z.2 (eval z.1 z.2 (leaves d) d) t
  rw [lookup,sum_eq_single_of_mem ((z,t),v) ((in_bank d z t v).mpr ⟨hz,ht,rfl⟩)]
  · exact (if_pos rfl).trans (root_eq d _ _ (mem_filter.mp ht).1)
  · rintro ⟨k,c⟩ hc hn
    exact if_neg fun h => hn (by
      change k = (z,t) at h
      subst k
      exact congrArg (fun x => ((z,t),x)) ((in_bank d z t c).mp hc).2.2)


def value (B : Roots) (k : ℕ) (t : Grade) :=
  ((∑ z ∈ types k, Cycles.evalCoeff k z.1 z.2 * (lookup B z t : ℤ)) /
    (k.factorial : ℤ)).toNat

def output (d : Expr V) :=
  let B := bank d
  (outputKeys (leaves d)).image fun z => (z,value B z.1 z.2)

theorem types_iff {z : ℕ × ℕ} : z ∈ types n ↔ z.1 + 2*z.2 ≤ n := by
  simp only [types,mem_filter,mem_product,mem_range]
  omega

theorem value_eq (d : Expr V) {k : ℕ} (hk : k ≤ leaves d) (ht : t ∈ triangle (leaves d)) :
    value (bank d) k t = runCell d k t.1 t.2 := by
  have h (z : ℕ × ℕ) (hz : z ∈ types k) := lookup_eq d
    (types_iff.mpr ((types_iff.mp hz).trans hk)) ht
  unfold value runCell
  exact congrArg (fun v : ℤ => (v / (k.factorial : ℤ)).toNat)
    (sum_congr rfl fun z hz => congrArg (fun x : ℕ => Cycles.evalCoeff k z.1 z.2 * (x : ℤ)) (h z hz))

theorem output_eq (d : Expr V) : output d = runAll d := by
  refine image_congr fun z hz => congrArg (Prod.mk z) ?_
  obtain ⟨h,h'⟩ := mem_filter.mp hz
  obtain ⟨hk,ht⟩ := mem_product.mp h
  exact value_eq d (Nat.le_of_lt_succ (mem_range.mp hk)) (mem_filter.mpr ⟨ht,h'⟩)

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : Expr V}

def solve (d : Expr V) :=
  if Expr.checkInput G d then some (output d) else none

theorem accepted_input (d : Expr V) :
    (solve G d).isSome = true ↔ Expr.Legal G d ∧ ∀ v, v ∈ d.vertices := by
  simp [solve,Expr.checkInput_iff]

open scoped Classical in
theorem roots_count (h : Expr.checkInput G d) {a b u s : ℕ}
    (hab : a + 2*b ≤ Fintype.card V) (hu : u ≤ Fintype.card V) (hsu : s ≤ u) :
    lookup (bank d) (a,b) (u,s) = forcedCount (fun p : PathSet G => p.val) a b u s := by
  obtain ⟨hl,ha⟩ := (Expr.checkInput_iff G d).mp h
  rw [← Outer.order_eq hl ha] at hab hu
  have ht : (u,s) ∈ triangle (leaves d) :=
    mem_filter.mpr ⟨(square_mem _).mpr ⟨hu,hsu.trans hu⟩,hsu⟩
  rw [lookup_eq d (types_iff.mpr hab) ht,cached_eq d _ _ _ _ hu (hsu.trans hu),
    evalTable,Plan.root_correct]
  refine (root_bridge G (Expr.equiv hl ha) (finalState ∘ d.plan.run) ?_ a b u s).symm
  intro x
  simpa only [Function.comp_apply,finalState,decide_eq_true_eq] using Expr.root hl ha x

theorem all_cells (h : Expr.checkInput G d) :
    solve G d = some (output d) ∧ output d = runAll d ∧
    (∀ k u s c : ℕ, ((k,u,s),c) ∈ output d ↔ k ≤ Fintype.card V ∧ u ≤ Fintype.card V ∧
      s ≤ u ∧ c = unorderedCount G k u s) ∧
    (∀ r ∈ output d, Outer.Fits (Fintype.card V) r) := by
  obtain ⟨hl,ha⟩ := (Expr.checkInput_iff G d).mp h
  refine ⟨if_pos h,output_eq d,?_⟩
  rw [output_eq,← Outer.order_eq hl ha]
  exact ⟨by rw [Outer.order_eq hl ha]; exact runAll_correct d G hl ha,
    fun _ hr => Outer.fits_output hl ha hr⟩
end Path103.Five
