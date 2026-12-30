import ExamplesBoundary103
import ExamplesPath103

namespace Path103.Examples
open Finset Geometry State Five Tables
open scoped Classical
noncomputable section

theorem placement_count (q : Fin 2 → Cell) (p : Fin 2 → State)
    (hp : ∀ i, tr .U (q i) = p i) (a b : ℕ)
    (ha : histFact (multiplicity q) = a) (hb : histFact (multiplicity p) = b) :
    (placements (tr .U) p q).card * a = b := by
  rw [← ha, ← hb]
  exact pairing_factor (tr .U) p q (by rw [show tr .U ∘ q = p from funext hp]; intro; rfl)

/-- Counts of actual placements, before testing the child tables. -/
theorem dead_placement :
    (placements (tr .U) (fun _ : Fin 2 => X) (fun _ : Fin 2 => (X,E))).card = 1 := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 by decide)
  exact placement_count _ _ (by decide) 2 2 (by decide) (by decide)

/-- Even at a non-root node, the empty words have just one assignment. -/
theorem empty_node {V : Type} (d : Expr V) (n : ℕ) (w : Tables.Slots 0 0 State) :
    readCell (Five.eval 0 0 n d) (multiplicity w.1) (multiplicity w.2) (0,0) = 1 := by
  rw [fixed_words d w (by simp [multiplicity]) (by simp [multiplicity])
    ((square_mem _).mpr ⟨Nat.zero_le _, Nat.zero_le _⟩)]
  let f : Tables.Slots 0 0 (Finset d.Z) := (Fin.elim0,Fin.elim0)
  apply card_eq_one.mpr
  refine ⟨f, ?_⟩
  ext g
  have h : score g = (0,0) := by
    change profile (hits g) = _
    simp [profile, hits_formula]
  simp only [mem_filter,mem_univ,true_and,mem_singleton,h,and_true]
  exact iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)

def doubled (v : Fin 3) := (pairSet path 2).filter fun p => v ∈ p.1 ∧ v ∈ p.2
def armState (A : Set3) := Expr.eval (fun i => decide (i ∈ A)) arms
def armWords (l r : State) := (doubled 1).filter fun p => armState p.1 = l ∧ armState p.2 = r

theorem doubled_counts :
    (doubled 0).card = 2 ∧ (doubled 1).card = 4 ∧ (doubled 2).card = 2 ∧
    (armWords D E).card = 1 ∧ (armWords E D).card = 1 ∧ (armWords S S).card = 2 := by
  unfold armWords doubled
  rw [overlap_pairs]
  decide

/-- The two local labels use x and z exactly once. The middle leaf
is chosen twice. Thus local scores are (2,2) and (1,0). -/
theorem local_scores :
    ∀ p ∈ doubled 1,
      (1 : Fin 3) ∈ p.1 ∧ (1 : Fin 3) ∈ p.2 ∧
      ((p.1 ∪ p.2) ∩ ({0,2} : Set3)).card = 2 ∧
      (((p.1 ∪ p.2) \ (p.1 ∩ p.2)) ∩ ({0,2} : Set3)).card = 2 := by
  rw [doubled, overlap_pairs]
  decide

theorem table_readback :
    lookup (bank edgeTree) (2,0) (2,0) = 1 ∧ lookup (bank edgeTree) (0,1) (2,0) = 1 ∧
    ((2,2,0),0) ∈ output edgeTree ∧
    lookup (bank pathTree) (2,0) (3,2) = 8 ∧ lookup (bank pathTree) (0,1) (3,2) = 0 ∧
    ((2,3,2),4) ∈ output pathTree ∧ ((2,3,3),2) ∈ output pathTree := by
  have ke := (Five.all_cells edge edge_check).2.2.1
  have kp := (Five.all_cells path path_check).2.2.1
  refine ⟨?_,?_,(ke _ _ _ _).mpr ⟨by decide,by decide,by decide,cancellation.2.2.symm⟩,
    ?_,?_,(kp _ _ _ _).mpr ⟨by decide,by decide,by decide,path_counts.2.2.1.symm⟩,
    (kp _ _ _ _).mpr ⟨by decide,by decide,by decide,path_counts.2.2.2.2.symm⟩⟩
  · rw [roots_count edge edge_check (by decide) (by decide) (by decide)]
    exact cancellation.1
  · rw [roots_count edge edge_check (by decide) (by decide) (by decide)]
    exact cancellation.2.1
  · rw [roots_count path path_check (by decide) (by decide) (by decide)]
    exact path_counts.1
  · rw [roots_count path path_check (by decide) (by decide) (by decide)]
    exact path_counts.2.1

end
end Path103.Examples
