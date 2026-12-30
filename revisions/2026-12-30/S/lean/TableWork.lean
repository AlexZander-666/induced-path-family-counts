import TableArithmetic

/-! Combinatorial loop counts, including pre-filter arrays and split candidates.
Stored row scans are counted separately in TableCost. -/
namespace Path103.Tables.Work
open Finset
variable {a b n : ℕ} {Q A : Type*}

def loop (s : Finset A) (f : A → ℕ) : ℕ := ∑ x ∈ s, (1 + f x)

theorem loop_bound {s : Finset A} {f : A → ℕ} {k m : ℕ} (hk : s.card ≤ k)
    (hm : ∀ x ∈ s, f x ≤ m) : loop s f ≤ k * (1 + m) :=
  (bounded_sum fun x hx ↦ Nat.add_le_add_left (hm x hx) 1).trans (Nat.mul_le_mul_right _ hk)

/-- A mixed radix key has a unique natural-valued array, even for n = 0. -/
theorem grid_exact [Fintype A] [DecidableEq A] (n : ℕ) :
    (grid A n).card = (n+1)^Fintype.card A := by
  unfold grid
  rw [card_image_of_injective]
  · simp
  · intro f g h
    exact funext fun i ↦ Fin.ext (congrFun h i)

/-- Charge candidate visits, component emissions and a pairwise comparison allowance. -/
def issue (k c : ℕ) : ℕ := c + c*k + c*c*(k+1)

theorem issue_mono {x y : ℕ} (k : ℕ) (h : x ≤ y) : issue k x ≤ issue k y :=
  Nat.add_le_add (Nat.add_le_add h (Nat.mul_le_mul_right _ h))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul h h))

def matrixSetup (k q c : ℕ) : ℕ := issue k c + c * (1 + q * (1 + k))

theorem matrixSetup_mono {x y : ℕ} (k q : ℕ) (h : x ≤ y) :
    matrixSetup k q x ≤ matrixSetup k q y :=
  Nat.add_le_add (issue_mono _ h) (Nat.mul_le_mul_right _ h)

def gradeBox (t : Grade) : Finset (Grade × Grade) :=
  let s := range (t.1 + 1) ×ˢ range (t.2 + 1)
  s ×ˢ s

theorem gradeBox_bound {t : Grade} (ht : t ∈ square n) :
    (gradeBox t).card ≤ (n+1)^4 := by
  obtain ⟨h₁,h₂⟩ := (square_mem _).mp ht
  have h := Nat.mul_le_mul (Nat.succ_le_succ h₁) (Nat.succ_le_succ h₂)
  simp only [gradeBox, card_product, card_range]
  rw [show 4 = 2 + 2 from rfl, Nat.pow_add, pow_two]
  exact Nat.mul_le_mul h h

def saveSetup (q ca cb ck : ℕ) : ℕ :=
  issue q ca + issue q cb + (ca+cb)*(q+1) + issue (q+q+2) ck

theorem saveSetup_mono {u v w x y z : ℕ} (q : ℕ) (hu : u ≤ x) (hv : v ≤ y) (hw : w ≤ z) :
    saveSetup q u v w ≤ saveSetup q x y z :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (issue_mono _ hu) (issue_mono _ hv))
    (Nat.mul_le_mul_right _ (Nat.add_le_add hu hv))) (issue_mono _ hw)

def saveCap (q n : ℕ) : ℕ := saveSetup q ((n+1)^q) ((n+1)^q) (keyCap q n)

def pairCap (q n : ℕ) : ℕ :=
  let k := q*q
  let D := matrixCap q n
  let J := matrixSetup k q D
  J + D * (1 + (J + D * (1 + (n+1)^4)))

def nodeCap (q n : ℕ) : ℕ := saveCap q n + keyCap q n * (1 + pairCap q n)
section Setup
variable [Fintype Q] [DecidableEq Q]

def saveCharge (Q : Type*) [Fintype Q] [DecidableEq Q] (a b n : ℕ) : ℕ :=
  saveSetup (Fintype.card Q) (grid Q a).card (grid Q b).card (keys Q a b n).card

theorem grid_bound (ha : a ≤ n) :
    (grid Q a).card ≤ (n+1)^Fintype.card Q :=
  (grid_card _).trans (Nat.pow_le_pow_left (Nat.succ_le_succ ha) _)

theorem saveCharge_bound (ha : a ≤ n) (hb : b ≤ n) :
    saveCharge Q a b n ≤ saveCap (Fintype.card Q) n :=
  saveSetup_mono _ (grid_bound ha) (grid_bound hb) (keys_bound ha hb)

def setup (Q : Type*) [Fintype Q] [DecidableEq Q] (a : ℕ) : ℕ :=
  matrixSetup (Fintype.card Q * Fintype.card Q) (Fintype.card Q) (grid (Q × Q) a).card

theorem setup_bound (ha : a ≤ n) :
    setup Q a ≤ matrixSetup (Fintype.card Q * Fintype.card Q) (Fintype.card Q)
      (matrixCap (Fintype.card Q) n) := by
  apply matrixSetup_mono
  simpa only [Fintype.card_prod, matrixCap] using grid_bound (Q := Q × Q) ha

def pairs (a b : ℕ) (δ : Q × Q → Q) (k : Key Q) : ℕ :=
  setup Q a + loop (feasible a δ k.1.1) fun _ ↦
    setup Q b + loop (feasible b δ k.1.2) fun _ ↦ (gradeBox k.2).card

theorem pairs_bound (δ : Q × Q → Q) (ha : a ≤ n) (hb : b ≤ n)
    {k : Key Q} (hk : k ∈ keys Q a b n) :
    pairs a b δ k ≤ pairCap (Fintype.card Q) n := by
  have aux {m : ℕ} (hm : m ≤ n) (p : Q → ℕ) :
      (feasible m δ p).card ≤ matrixCap (Fintype.card Q) n := by
    apply (feasible_card _ _ _).trans
    rw [matrixCap, Fintype.card_prod]
    exact Nat.pow_le_pow_left (Nat.succ_le_succ hm) _
  refine Nat.add_le_add (setup_bound ha) (loop_bound (aux ha _) fun _ _ ↦ ?_)
  refine Nat.add_le_add (setup_bound hb) (loop_bound (aux hb _) fun _ _ ↦ ?_)
  exact gradeBox_bound (mem_product.mp hk).2
end Setup

def rootCap (q n : ℕ) : ℕ :=
  let D := (n+1)^q
  let J := matrixSetup q 2 D + n
  J + D * (1 + (J + D))

def gridCap (q n : ℕ) : ℕ := (n+n)*nodeCap q n + rootCap q n

section Trees
variable [Fintype Q] [DecidableEq Q]

/-- Charge both setup passes even if a producer shares its inner grid across keys. -/
def build (a b n : ℕ) : Code Q → ℕ
  | .leaf _ _ => saveCharge Q a b n
  | .node δ l r => build a b n l + build a b n r +
      (saveCharge Q a b n + loop (keys Q a b n) (pairs a b δ))

def root (a b : ℕ) (ok : Q → Bool) : ℕ :=
  (matrixSetup (Fintype.card Q) 2 (grid Q a).card + a) +
  loop (feasible a ok (multiplicity (allTrue a))) fun _ ↦
    (matrixSetup (Fintype.card Q) 2 (grid Q b).card + b) +
    (feasible b ok (multiplicity (allTrue b))).card

def work (a b n : ℕ) (ok : Q → Bool) (C : Code Q) : ℕ := build a b n C + root a b ok

theorem root_bound (ok : Q → Bool) (ha : a ≤ n) (hb : b ≤ n) :
    root a b ok ≤ rootCap (Fintype.card Q) n := by
  have aux {m : ℕ} (hm : m ≤ n) (p : Bool → ℕ) :
      (feasible m ok p).card ≤ (n+1)^Fintype.card Q :=
    (feasible_card _ _ _).trans (Nat.pow_le_pow_left (Nat.succ_le_succ hm) _)
  refine Nat.add_le_add (Nat.add_le_add (matrixSetup_mono _ _ (grid_bound ha)) ha)
    (loop_bound (aux ha _) fun _ _ ↦ ?_)
  exact Nat.add_le_add (Nat.add_le_add (matrixSetup_mono _ _ (grid_bound hb)) hb) (aux hb _)

theorem build_bound (C : Code Q) (ha : a ≤ n) (hb : b ≤ n) :
    build a b n C ≤ (C.branches + C.branches + 1) * nodeCap (Fintype.card Q) n := by
  induction C with
  | leaf e s =>
    rw [build, Code.branches, Nat.zero_add, Nat.one_mul]
    exact (saveCharge_bound ha hb).trans (Nat.le_add_right _ _)
  | node δ l r ihl ihr =>
    rw [build, Code.branches]
    have eq : l.branches + r.branches + 1 + (l.branches + r.branches + 1) + 1 =
        (l.branches + l.branches + 1) + (r.branches + r.branches + 1) + 1 := by omega
    rw [eq, Nat.succ_mul, Nat.add_mul]
    refine Nat.add_le_add (Nat.add_le_add ihl ihr) (Nat.add_le_add (saveCharge_bound ha hb) ?_)
    exact loop_bound (keys_bound ha hb) fun _ hk ↦ pairs_bound δ ha hb hk

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Work other than the cache scans, for one pair of class sizes and one result cell. -/
theorem work_bound (T : Plan Q V) (ok : Q → Bool) (hV : Fintype.card V ≤ n)
    (ha : a ≤ n) (hb : b ≤ n) :
    work a b n ok T.code ≤ gridCap (Fintype.card Q) n := by
  have he := T.branches_size
  exact Nat.add_le_add ((build_bound T.code ha hb).trans
    (Nat.mul_le_mul_right _ (by omega))) (root_bound ok ha hb)

end Trees
end Path103.Tables.Work

#print axioms Path103.Tables.Work.grid_exact
#print axioms Path103.Tables.Work.pairs_bound
#print axioms Path103.Tables.Work.work_bound
