import ExamplesPairs103

/-! Concrete labelled trees. The full-cover pair classification uses the
endpoint implication and the size of the intersection. -/
namespace Path103.Examples
open Finset Geometry State Five
open scoped Classical
noncomputable section

def edge : SimpleGraph (Fin 2) := ⊤
def edgeTree : Expr (Fin 2) := .node .J (.leaf 0) (.leaf 1)
instance : DecidableRel edge.Adj := fun i j => inferInstanceAs (Decidable (i ≠ j))

def path : SimpleGraph (Fin 3) where
  Adj i j := i ≠ j ∧ (i = 1 ∨ j = 1)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
instance : DecidableRel path.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (i = 1 ∨ j = 1)))

def arms : Expr (Fin 3) := .node .U (.leaf 0) (.leaf 2)
def pathTree : Expr (Fin 3) := .node .J arms (.leaf 1)
def chord : Expr (Fin 3) := .node .J (.leaf 0) (.leaf 2)
def triangleTree : Expr (Fin 3) := .node .J chord (.leaf 1)

theorem edge_check : Expr.checkInput edge edgeTree := by decide
theorem path_check : Expr.checkInput path pathTree := by decide
theorem chord_check : Expr.checkInput (⊤ : SimpleGraph (Fin 3)) triangleTree := by decide

theorem whole_states :
    Expr.eval (fun _ => true) arms = D ∧ Expr.eval (fun _ => true) pathTree = F ∧
    Expr.eval (fun _ => true) chord = F ∧ Expr.eval (fun _ => true) triangleTree = X := by
  decide

theorem edge_full : IsInducedPathSet edge univ :=
  (Expr.checked_eval edge edge_check _).mp (by decide)

theorem edge_paths : Fintype.card (PathSet edge) = 3 := by
  let A : Finset (Finset (Fin 2)) := {{0},{1},univ}
  have ha : A.card = 3 := by decide
  rw [← ha, Fintype.card_subtype]
  apply congrArg Finset.card
  ext B
  simp only [mem_filter, mem_univ, true_and, A, mem_insert, mem_singleton]
  constructor
  · intro h
    have lo := card_pos.mpr h.1
    have hi := card_le_univ B
    rw [Fintype.card_fin] at hi
    by_cases he : B.card = 2
    · exact Or.inr (Or.inr ((card_eq_iff_eq_univ _).mp (by rwa [Fintype.card_fin])))
    obtain ⟨x,rfl⟩ := card_eq_one.mp (show B.card = 1 by omega)
    have hx : x = 0 ∨ x = 1 := by omega
    rcases hx with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · rintro (rfl|rfl|rfl)
    · exact single_path _ _
    · exact single_path _ _
    · exact edge_full

theorem repeated_pair : pairSet edge 0 = {(univ, univ)} := by
  ext ⟨A,B⟩
  simp only [pairSet,mem_filter,mem_univ,true_and,add_zero,card_eq_iff_eq_univ,
    mem_singleton,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,_,h⟩
    exact ⟨eq_univ_iff_forall.mpr (fun i => (mem_inter.mp (h.symm ▸ mem_univ i)).1),
      eq_univ_iff_forall.mpr (fun i => (mem_inter.mp (h.symm ▸ mem_univ i)).2)⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨edge_full,edge_full,union_idempotent _,inter_self _⟩

theorem cancellation :
    T edge 2 0 2 0 = 1 ∧ T edge 0 1 2 0 = 1 ∧ unorderedCount edge 2 2 0 = 0 := by
  have a := two_count edge 0
  have b := heavy_full edge edge_full
  rw [Fintype.card_fin, repeated_pair, card_singleton] at a
  rw [Fintype.card_fin] at b
  have e := signed_two edge 2 0
  rw [a,b] at e
  exact ⟨a,b,by omega⟩

abbrev Set3 := Finset (Fin 3)
abbrev Pair3 := Set3 × Set3
def xy : Set3 := {0,1}
def yz : Set3 := {1,2}

theorem ext3 {A B : Set3} : A = B ↔
    (0 ∈ A ↔ 0 ∈ B) ∧ (1 ∈ A ↔ 1 ∈ B) ∧ (2 ∈ A ↔ 2 ∈ B) := by
  refine ⟨by rintro rfl; simp, fun h => Finset.ext fun i => ?_⟩
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl|rfl|rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem through_middle {A : Set3} (h : IsInducedPathSet path A)
    (hx : 0 ∈ A) (hz : 2 ∈ A) : A = univ := by
  have hy : 1 ∈ A := by
    by_contra hn
    have bad := (Expr.checked_eval path path_check A).mpr h
    simp only [pathTree, arms, Expr.eval, hx, hz, hn, decide_true, decide_false,
      Bool.false_eq_true, if_true, if_false] at bad
    exact (by decide : ¬accept (delta .J (delta .U S S) E)) bad
  exact ext3.mpr (by simp [hx,hy,hz])

/-- Unless one path is the whole graph, the two endpoints must split. -/
theorem split_ends {A B : Set3} (ha : IsInducedPathSet path A)
    (hb : IsInducedPathSet path B) (hu : A ∪ B = univ) (na : A ≠ univ) (nb : B ≠ univ) :
    (0 ∈ A ∧ 2 ∉ A ∧ 0 ∉ B ∧ 2 ∈ B) ∨ (0 ∈ B ∧ 2 ∉ B ∧ 0 ∉ A ∧ 2 ∈ A) := by
  have ax := fun hx hz => na (through_middle ha hx hz)
  have bx := fun hx hz => nb (through_middle hb hx hz)
  have h (v : Fin 3) : v ∈ A ∨ v ∈ B := mem_union.mp (hu.symm ▸ mem_univ v)
  have h0 := h 0
  have h2 := h 2
  grind

def overlap : Finset Pair3 :=
  {(xy,yz),(yz,xy),(univ,{0}),({0},univ),(univ,{1}),({1},univ),(univ,{2}),({2},univ)}
def disjointPairs : Finset Pair3 := {(xy,{2}),({2},xy),(yz,{0}),({0},yz)}

theorem witnesses (s : ℕ) (C : Finset Pair3)
    (h : ∀ p ∈ C, (accept (Expr.eval (fun i => decide (i ∈ p.1)) pathTree) ∧
      accept (Expr.eval (fun i => decide (i ∈ p.2)) pathTree) ∧ p.1 ∪ p.2 = univ ∧
      (p.1 ∩ p.2).card + s = 3)) : C ⊆ pairSet path s := by
  intro p hp
  obtain ⟨a,b,u,i⟩ := h p hp
  exact mem_filter.mpr ⟨mem_univ _, (Expr.checked_eval path path_check _).mp a,
    (Expr.checked_eval path path_check _).mp b, u, by rwa [Fintype.card_fin]⟩

theorem overlap_pairs : pairSet path 2 = overlap := by
  refine Subset.antisymm ?_ (witnesses _ _ (by decide))
  rintro ⟨A,B⟩ h
  obtain ⟨ha,hb,hu,hi⟩ := (mem_filter.mp h).2
  change (A ∩ B).card + 2 = 3 at hi
  obtain ⟨v,hv⟩ := card_eq_one.mp (show (A ∩ B).card = 1 by omega)
  have vv : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  by_cases na : A = univ
  · subst A
    rw [univ_inter] at hv
    rw [hv]
    rcases vv with rfl|rfl|rfl <;> decide
  by_cases nb : B = univ
  · subst B
    rw [inter_univ] at hv
    rw [hv]
    rcases vv with rfl|rfl|rfl <;> decide
  have hm := mem_inter.mp (show v ∈ A ∩ B by rw [hv]; simp)
  have sp := split_ends ha hb hu na nb
  have hy : v = 1 := by grind
  subst v
  have e : (A = xy ∧ B = yz) ∨ (A = yz ∧ B = xy) := by
    simp [ext3, xy, yz]
    grind
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

theorem partition_pairs : pairSet path 3 = disjointPairs := by
  refine Subset.antisymm ?_ (witnesses _ _ (by decide))
  rintro ⟨A,B⟩ h
  obtain ⟨ha,hb,hu,hi⟩ := (mem_filter.mp h).2
  change (A ∩ B).card + 3 = 3 at hi
  have h0 := card_eq_zero.mp (show (A ∩ B).card = 0 by omega)
  have na : A ≠ univ := by
    rintro rfl
    rw [univ_inter] at h0
    exact hb.1.ne_empty h0
  have nb : B ≠ univ := by
    rintro rfl
    rw [inter_univ] at h0
    exact ha.1.ne_empty h0
  have sp := split_ends ha hb hu na nb
  have hy := mem_union.mp (show (1 : Fin 3) ∈ A ∪ B by rw [hu]; simp)
  have hn : 1 ∈ A → 1 ∉ B := fun a b =>
    notMem_empty _ (h0 ▸ mem_inter.mpr ⟨a,b⟩)
  have e : (A = xy ∧ B = {2}) ∨ (A = {2} ∧ B = xy) ∨
      (A = yz ∧ B = {0}) ∨ (A = {0} ∧ B = yz) := by
    simp [ext3, xy, yz]
    grind
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

theorem path_counts :
    T path 2 0 3 2 = 8 ∧ T path 0 1 3 2 = 0 ∧ unorderedCount path 2 3 2 = 4 ∧
    T path 2 0 3 3 = 4 ∧ unorderedCount path 2 3 3 = 2 := by
  have a := two_count path 2
  have b := heavy_zero path 3 2 (by decide)
  have c := two_count path 3
  rw [Fintype.card_fin, overlap_pairs, show overlap.card = 8 by decide] at a
  rw [Fintype.card_fin, partition_pairs, show disjointPairs.card = 4 by decide] at c
  have e := signed_two path 3 2
  have f := signed_two path 3 3
  rw [a,b] at e
  rw [c,heavy_zero path 3 3 (by decide)] at f
  exact ⟨a,b,by omega,c,by omega⟩

end
end Path103.Examples
