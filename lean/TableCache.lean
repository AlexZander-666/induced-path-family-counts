import TableGrid

/-! Explicit memoization with a finite key set. No word type occurs in executable loops. -/
namespace Path103.Tables
open Finset
variable {a b n : ℕ} {Q : Type*}

abbrev Key (Q : Type*) := ((Q → ℕ) × (Q → ℕ)) × Grade
abbrev Cache (Q : Type*) := Finset (Key Q × ℕ)

def square (n : ℕ) : Finset Grade := range (n+1) ×ˢ range (n+1)

theorem square_mem (t : Grade) : t ∈ square n ↔ t.1 ≤ n ∧ t.2 ≤ n := by
  simp only [square, mem_product, mem_range, Nat.lt_succ_iff]

theorem splits_bounded {t : Grade} (ht : t ∈ square n) {w : Grade × Grade}
    (hw : w ∈ splits t) : w.1 ∈ square n ∧ w.2 ∈ square n := by
  have h := (mem_splits w.1 w.2 t).mp hw
  subst t
  rw [square_mem, Prod.fst_add, Prod.snd_add] at ht
  rw [square_mem, square_mem]
  omega

section Cache
variable [Fintype Q] [DecidableEq Q]

def histograms (Q : Type*) [Fintype Q] [DecidableEq Q] (a : ℕ) : Finset (Q → ℕ) :=
  (grid Q a).filter fun p ↦ ∑ i, p i = a

theorem histograms_iff (p : Q → ℕ) :
    p ∈ histograms Q a ↔ ∃ f : Fin a → Q, multiplicity f = p := by
  constructor
  · exact fun hp ↦ realize p (mem_filter.mp hp).2
  · rintro ⟨f,rfl⟩
    exact mem_filter.mpr ⟨hist_mem f, hist_total f⟩

def keys (Q : Type*) [Fintype Q] [DecidableEq Q] (a b n : ℕ) : Finset (Key Q) :=
  (histograms Q a ×ˢ histograms Q b) ×ˢ square n

def save (a b n : ℕ) (T : GridTable Q) : Cache Q :=
  (keys Q a b n).image fun k ↦ (k, T k.1.1 k.1.2 k.2)

def readCell (C : Cache Q) : GridTable Q :=
  fun p q t ↦ ∑ row ∈ C, if row.1 = ((p,q),t) then row.2 else 0

theorem read_save (T : GridTable Q) (p : Slots a b Q) {t : Grade} (ht : t ∈ square n) :
    onWords a b (readCell (save a b n T)) p t = onWords a b T p t := by
  have hk : ((multiplicity p.1, multiplicity p.2), t) ∈ keys Q a b n :=
    mem_product.mpr ⟨mem_product.mpr ⟨(histograms_iff _).mpr ⟨p.1,rfl⟩,
      (histograms_iff _).mpr ⟨p.2,rfl⟩⟩,ht⟩
  unfold onWords readCell save
  rw [sum_image (fun _ _ _ _ h ↦ congrArg Prod.fst h)]
  exact (sum_ite_eq' _ _ (fun k : Key Q ↦ T k.1.1 k.1.2 k.2)).trans (if_pos hk)

theorem keys_bound (ha : a ≤ n) (hb : b ≤ n) :
    (keys Q a b n).card ≤ (n+1)^(Fintype.card Q + Fintype.card Q + 2) := by
  have aux {m : ℕ} (hm : m ≤ n) :
      (histograms Q m).card ≤ (n+1)^Fintype.card Q :=
    (card_filter_le _ _).trans ((grid_card _).trans (Nat.pow_le_pow_left (Nat.succ_le_succ hm) _))
  rw [keys, card_product, card_product, Nat.pow_add, Nat.pow_add]
  apply Nat.mul_le_mul (Nat.mul_le_mul (aux ha) (aux hb))
  simp [square, pow_two]

theorem save_bound (T : GridTable Q) (ha : a ≤ n) (hb : b ≤ n) :
    (save a b n T).card ≤ (n+1)^(Fintype.card Q + Fintype.card Q + 2) :=
  card_image_le.trans (keys_bound ha hb)
end Cache

/-- Finite instruction tree obtained by forgetting the proofs and the vertex types. -/
inductive Code (Q : Type*) where
  | leaf (e s : Q)
  | node (δ : Q × Q → Q) (l r : Code Q)

namespace Code
variable [Fintype Q] [DecidableEq Q]

def eval (a b n : ℕ) : Code Q → Cache Q
  | .leaf e s => save a b n (gridLeaf e s)
  | .node δ l r =>
    let L := l.eval a b n
    let R := r.eval a b n
    save a b n (gridMerge a b δ (readCell L) (readCell R))

def count (a b n : ℕ) (ok : Q → Bool) (C : Code Q) (t : Grade) : ℕ :=
  gridRoot a b ok (readCell (C.eval a b n)) t

theorem eval_bound (C : Code Q) (ha : a ≤ n) (hb : b ≤ n) :
    (C.eval a b n).card ≤ (n+1)^(Fintype.card Q + Fintype.card Q + 2) := by
  cases C <;> rw [eval] <;> exact save_bound _ ha hb

end Code

namespace Plan
variable {Z : Type} [Fintype Z] [DecidableEq Z]

noncomputable def code (T : Plan Q Z) : Code Q :=
  Plan.rec (motive := fun _ _ _ _ ↦ Code Q) (fun e s _ ↦ Code.leaf e s)
    (fun δ _ _ l r ↦ Code.node δ l r) T

variable [Fintype Q] [DecidableEq Q]

theorem cached_table (T : Plan Q Z) (p : Slots a b Q) {t : Grade} (ht : t ∈ square n) :
    onWords a b (readCell (T.code.eval a b n)) p t = T.table a b p t := by
  induction T generalizing p t with
  | leaf e s ne =>
    change onWords a b (readCell ((Code.leaf e s).eval a b n)) p t = leafTable e s p t
    rw [Code.eval, read_save _ p ht, gridLeaf_correct]
  | node δ l r ihl ihr =>
    change onWords a b (readCell ((Code.node δ l.code r.code).eval a b n)) p t =
      mergeTable δ (l.table a b) (r.table a b) p t
    rw [Code.eval, read_save _ p ht, gridMerge_correct]
    unfold mergeTable
    refine sum_congr rfl fun M _ ↦ sum_congr rfl fun H _ ↦ congrArg₂ Nat.mul rfl ?_
    refine sum_congr rfl fun w hw ↦ ?_
    obtain ⟨h₁,h₂⟩ := splits_bounded ht hw
    exact congrArg₂ (· * ·) (ihl _ h₁) (ihr _ h₂)

/-- Exact for every cutoff containing the target grade. No bound on class sizes is needed. -/
theorem cached_root (a b : ℕ) (T : Plan Q Z) (ok : Q → Bool) {t : Grade} (ht : t ∈ square n) :
    T.code.count a b n ok t = rootCount a b (ok ∘ T.run) t := by
  rw [Code.count, gridRoot_correct, ← root_correct]
  unfold acceptTable
  refine sum_congr rfl fun M _ ↦ sum_congr rfl fun H _ ↦ ?_
  rw [cached_table _ _ ht]

end Plan
end Path103.Tables

#print axioms Path103.Tables.histograms_iff
#print axioms Path103.Tables.Code.eval_bound
#print axioms Path103.Tables.Plan.cached_root
