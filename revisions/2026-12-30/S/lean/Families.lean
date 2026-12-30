import FiveVisits
namespace Path103.Five
open Geometry Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {d : Expr V}

def hit (T : Finset (PathSet G)) (x : V) := (T.filter fun P => x ∈ P.val).card
def cover (T : Finset (PathSet G)) := ∀ x, 0 < hit T x
def partition (T : Finset (PathSet G)) := ∀ x, hit T x = 1

theorem cover_iff (T : Finset (PathSet G)) :
    (setProfile Subtype.val T).1 = Fintype.card V ↔ cover T := by
  change (univ.filter (fun x => 0 < hit T x)).card = _ ↔ _
  simp only [card_eq_iff_eq_univ,eq_univ_iff_forall,mem_filter,mem_univ,true_and,cover]

theorem partition_iff (T : Finset (PathSet G)) :
    (setProfile Subtype.val T).2 = Fintype.card V ↔ partition T := by
  change (univ.filter (fun x => hit T x = 1)).card = _ ↔ _
  simp only [card_eq_iff_eq_univ,eq_univ_iff_forall,mem_filter,mem_univ,true_and,partition]

omit [Fintype V] in
theorem covers_of_partition {T : Finset (PathSet G)} (h : partition T) : cover T :=
  fun x => by rw [h x]; decide

def families (G : SimpleGraph V) (P : Finset (PathSet G) → Prop) (k : ℕ) :=
  univ.filter fun T => T.card = k ∧ P T

theorem covers (G : SimpleGraph V) (k : ℕ) :
    (∑ s ∈ range (Fintype.card V + 1), unorderedCount G k (Fintype.card V) s) =
      (families G cover k).card := by
  have hmap : Set.MapsTo (fun T : Finset (PathSet G) => (setProfile Subtype.val T).2)
      ↑(families G cover k) ↑(range (Fintype.card V+1)) :=
    fun _ _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _))
  rw [card_eq_sum_card_fiberwise hmap]
  refine sum_congr rfl fun s _ => congrArg Finset.card ?_
  ext T
  simp only [families,mem_filter,mem_univ,true_and,Prod.ext_iff,cover_iff,and_assoc]

theorem partitions (G : SimpleGraph V) (k : ℕ) :
    unorderedCount G k (Fintype.card V) (Fintype.card V) = (families G partition k).card := by
  unfold unorderedCount families
  refine congrArg Finset.card ?_
  ext T
  simp only [mem_filter,mem_univ,true_and,Prod.ext_iff,cover_iff,partition_iff]
  exact and_congr_right fun _ => ⟨And.right,fun h => ⟨covers_of_partition h,h⟩⟩

theorem empty_family (G : SimpleGraph V) (u s : ℕ) :
    unorderedCount G 0 u s = if (u,s) = (0,0) then 1 else 0 := by
  have he : setProfile Subtype.val (∅ : Finset (PathSet G)) = (0,0) := by
    simp [setProfile,profile]
  have heq : (univ.filter (fun T : Finset (PathSet G) =>
      T.card = 0 ∧ setProfile Subtype.val T = (u,s))) =
      if (u,s) = (0,0) then {∅} else ∅ := by
    ext T
    by_cases ht : T = ∅
    · subst T; split <;> simp_all [eq_comm]
    · split <;> simp [ht]
  rw [unorderedCount,heq]
  split <;> simp

theorem no_empty_union (G : SimpleGraph V) {k : ℕ} (hk : 0 < k) (s : ℕ) :
    unorderedCount G k 0 s = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro T hT
  obtain ⟨hc,hp⟩ := (mem_filter.mp hT).2
  obtain ⟨P,hP⟩ := card_pos.mp (hc.symm ▸ hk : 0 < T.card)
  obtain ⟨x,hx⟩ := P.property.1
  have hhit : 0 < hit T x := card_pos.mpr ⟨P,mem_filter.mpr ⟨hP,hx⟩⟩
  have hpos : 0 < (setProfile Subtype.val T).1 :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hhit⟩⟩
  rw [hp] at hpos
  exact Nat.lt_irrefl _ hpos


omit [Fintype V] [DecidableEq V] in
theorem single_path (G : SimpleGraph V) (v : V) : IsInducedPathSet G {v} := by
  refine ⟨singleton_nonempty _, (Fintype.equivFinOfCardEq
    (Fintype.card_coe (s := ({v} : Finset V)))).symm,?_⟩
  intro i j
  have hi := i.isLt
  have hj := j.isLt
  have hc := card_singleton v
  have eq : i = j := Fin.ext (by omega)
  subst j
  simp

def singletonPath (G : SimpleGraph V) (x : V) : PathSet G := ⟨{x},single_path G x⟩
def singlesFamily (G : SimpleGraph V) := univ.image (singletonPath G)
theorem singles_spec (G : SimpleGraph V) :
    (singlesFamily G).card = Fintype.card V ∧ partition (singlesFamily G) := by
  have hinj : Function.Injective (singletonPath G) := fun x y h =>
    singleton_injective (congrArg Subtype.val h)
  constructor
  · rw [singlesFamily,card_image_of_injective _ hinj,card_univ]
  · intro x
    have he : ((singlesFamily G).filter fun P => x ∈ P.val) = {singletonPath G x} := by
      ext P
      rw [mem_filter,mem_singleton]
      constructor
      · rintro ⟨h,hx⟩
        obtain ⟨y,_,rfl⟩ := mem_image.mp h
        exact congrArg (singletonPath G) (mem_singleton.mp hx).symm
      · rintro rfl
        exact ⟨mem_image_of_mem _ (mem_univ x),mem_singleton_self _⟩
    exact card_eq_one.mpr ⟨_,he⟩

def coverValue (d : Expr V) (k : ℕ) :=
  ∑ s ∈ range (leaves d+1), value (bank d) k (leaves d,s)
def partValue (d : Expr V) (k : ℕ) := value (bank d) k (leaves d,leaves d)

theorem full_rows (h : Supplied G d) {k : ℕ} (hk : k ≤ leaves d) :
    coverValue d k = (families G cover k).card ∧
    partValue d k = (families G partition k).card := by
  obtain ⟨hl,ha⟩ := supplied_iff.mp h
  have f (s : ℕ) (hs : s ≤ leaves d) :
      value (bank d) k (leaves d,s) = unorderedCount G k (Fintype.card V) s := by
    rw [value_eq d hk (mem_filter.mpr ⟨(Tables.square_mem _).mpr ⟨le_rfl,hs⟩,hs⟩)]
    exact (runCell_correct d G hl ha k _ _ le_rfl hs).trans
      (congrArg (fun n => unorderedCount G k n s) (Outer.order_eq hl ha))
  constructor
  · rw [coverValue,← covers,← Outer.order_eq hl ha]
    refine sum_congr rfl fun s hs => ?_
    rw [f s (Nat.le_of_lt_succ (mem_range.mp hs)),Outer.order_eq hl ha]
  · rw [partValue,f _ le_rfl,Outer.order_eq hl ha,partitions]


/-- The first nonzero row, with a smaller-row exclusion over *all* families. -/
def First (n : ℕ) (f : ℕ → ℕ) (k : ℕ) :=
  k ≤ n ∧ 0 < f k ∧ ∀ j, j < k → f j = 0

theorem first_spec (P : Finset (PathSet G) → Prop) (hP : P (singlesFamily G))
    (n : ℕ) (hn : n = Fintype.card V) (f : ℕ → ℕ)
    (hf : ∀ k, k ≤ n → f k = (families G P k).card) :
    ∃ k, First n f k ∧ (∃ T, T.card = k ∧ P T) ∧ ∀ T, P T → k ≤ T.card := by
  have hiff (k : ℕ) (hk : k ≤ n) :
      0 < f k ↔ ∃ T : Finset (PathSet G), T.card = k ∧ P T := by
    rw [hf k hk,card_pos]
    simp [Finset.Nonempty,families]
  have hex : ∃ k, k ≤ n ∧ 0 < f k :=
    ⟨n,le_rfl,(hiff n le_rfl).mpr ⟨_,(singles_spec G).1.trans hn.symm,hP⟩⟩
  have hm := Nat.find_spec hex
  refine ⟨Nat.find hex,⟨hm.1,hm.2,?_⟩,(hiff _ hm.1).mp hm.2,?_⟩
  · intro j hj
    exact Nat.eq_zero_of_not_pos fun h => (Nat.not_le_of_lt hj)
      (Nat.find_min' hex ⟨hj.le.trans hm.1,h⟩)
  · intro T hT
    by_cases h : T.card ≤ n
    · exact Nat.find_min' hex ⟨h,(hiff _ h).mpr ⟨T,rfl,hT⟩⟩
    · exact hm.1.trans (Nat.le_of_not_ge h)

theorem minima (h : Supplied G d) :
    (∃ k, First (leaves d) (coverValue d) k ∧
      (∃ T : Finset (PathSet G), T.card = k ∧ cover T) ∧
      ∀ T : Finset (PathSet G), cover T → k ≤ T.card) ∧
    (∃ k, First (leaves d) (partValue d) k ∧
      (∃ T : Finset (PathSet G), T.card = k ∧ partition T) ∧
      ∀ T : Finset (PathSet G), partition T → k ≤ T.card) := by
  obtain ⟨hl,ha⟩ := supplied_iff.mp h
  have hn := Outer.order_eq hl ha
  have ht := (singles_spec G).2
  exact ⟨first_spec cover (covers_of_partition ht) _ hn _ (fun _ hk => (full_rows h hk).1),
    first_spec partition ht _ hn _ (fun _ hk => (full_rows h hk).2)⟩

end
end Path103.Five
