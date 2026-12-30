import Join

namespace Path103.Geometry
open Finset State

instance : Fintype State := ⟨{E,S,P,D,F,X},by intro q; cases q <;> simp⟩

instance : DecidablePred isPort := fun q ↦ by unfold isPort; infer_instance
instance : DecidablePred accept := fun q ↦ by unfold accept; infer_instance

def pairs (l r : State) : Prop :=
  (isPort l ∧ isPort r) ∨ (l = S ∧ r = D) ∨ (l = D ∧ r = S)

instance (l r : State) : Decidable (pairs l r) := by unfold pairs; infer_instance

/-- Composition for the three rows of operations in §2. -/
def delta (o : Op) (l r : State) : State :=
  if r = E then l
  else if l = E then (if o = .A then (if accept r then F else X) else r)
  else if o = .U ∧ isPort l ∧ isPort r then D
  else if o = .A ∧ l = S ∧ isPort r then P
  else if o ≠ .U ∧ pairs l r then F
  else X

@[simp] theorem dead_left (o : Op) (r : State) : delta o X r = X := by
  cases o <;> cases r <;> decide

@[simp] theorem dead_right (o : Op) (l : State) : delta o l X = X := by
  cases o <;> cases l <;> decide

def row (o : Op) (q : State) : List State := [E,S,P,D,F,X].map (delta o q)

/-- Independent literal transcription of §2, including removal of all right marks. -/
theorem literal_table :
    [E,S,P,D,F,X].map (row .U) =
      [[E,S,P,D,F,X],[S,D,D,X,X,X],[P,D,D,X,X,X],
       [D,X,X,X,X,X],[F,X,X,X,X,X],[X,X,X,X,X,X]] ∧
    [E,S,P,D,F,X].map (row .J) =
      [[E,S,P,D,F,X],[S,F,F,F,X,X],[P,F,F,X,X,X],
       [D,F,X,X,X,X],[F,X,X,X,X,X],[X,X,X,X,X,X]] ∧
    [E,S,P,D,F,X].map (row .A) =
      [[E,F,F,X,F,X],[S,P,P,F,X,X],[P,F,F,X,X,X],
       [D,F,X,X,X,X],[F,X,X,X,X,X],[X,X,X,X,X,X]] := by decide

open scoped Classical
noncomputable section
variable {V : Type*} {G : SimpleGraph V} {L R M N : Finset V} {a b : V}
    {o : Op}

def marks (o : Op) (M N : Finset V) : Finset V :=
  if o = .A then M else M ∪ N

theorem Port.nonempty (h : Port G L M) : M.Nonempty := card_pos.mp (by rw [h.2]; decide)

theorem Duo.marked (h : Duo G L M) : M.Nonempty := card_pos.mp (by rw [h.2]; decide)

theorem classify_drop (hl : L.Nonempty) :
    classify G L ∅ = if accept (classify G L M) then F else X := by
  have hp : ¬Port G L ∅ := fun p ↦ by simpa using p.2
  have hd : ¬Duo G L ∅ := fun d ↦ by simpa using d.2
  rw [if_congr classify_line rfl rfl]
  simp [classify,hp,hd,hl.ne_empty]

namespace Cut

variable (h : Cut G L R M N (o ≠ .U))
include h

theorem paths (hl : L.Nonempty) (hr : R.Nonempty) :
    Line G (L ∪ R) ↔ o ≠ .U ∧ pairs (classify G L M) (classify G R N) := by
  simp only [pairs,classify_port,classify_single,classify_duo]
  by_cases hc : o ≠ .U ∧ M.Nonempty ∧ N.Nonempty
  · rw [h.line_cases hc.1 hc.2.1 hc.2.2]
    exact ⟨fun e ↦ ⟨hc.1, by tauto⟩, fun e ↦ by tauto⟩
  · constructor
    · exact fun hp ↦ (h.no_conn hl hr hc hp.1).elim
    rintro ⟨hj,(⟨pl,pr⟩ | ⟨⟨pl,_⟩,dr⟩ | ⟨dl,pr,_⟩)⟩
    · exact (hc ⟨hj,pl.nonempty,pr.nonempty⟩).elim
    · exact (hc ⟨hj,pl.nonempty,dr.marked⟩).elim
    · exact (hc ⟨hj,dl.marked,pr.nonempty⟩).elim

theorem dual (hl : L.Nonempty) (hr : R.Nonempty) :
    Duo G (L ∪ R) (marks o M N) ↔
      o = .U ∧ isPort (classify G L M) ∧ isPort (classify G R N) := by
  simp only [classify_port]
  by_cases hu : o = .U
  · subst o
    exact (h.nojoin_duo (by simp) hl hr).trans (by simp)
  simp only [hu,false_and,iff_false]
  intro hd
  have sb : marks o M N ⊆ M ∪ N := by
    unfold marks; split_ifs
    · exact subset_union_left
    · exact Subset.rfl
  have ha : Anchored G (L ∪ R) (M ∪ N) :=
    fun p hp hm ↦ hd.1.anchor p hp (fun x hx ↦ hm x (sb hx))
  exact h.no_duo hu ((h.child_anchor ha).nonempty hl)
    ((h.child_anchor_r ha).nonempty hr) sb hd

theorem port_cases (hl : L.Nonempty) (hr : R.Nonempty) :
    Port G (L ∪ R) (marks o M N) ↔
      o = .A ∧ classify G L M = S ∧ isPort (classify G R N) := by
  simp only [classify_port,classify_single]
  constructor
  · intro pp
    have hp := pp.line
    have hc : o ≠ .U ∧ M.Nonempty ∧ N.Nonempty := by
      by_contra hn
      exact h.no_conn hl hr hn hp.1
    obtain ⟨hj,hm,hn⟩ := hc
    have sz := pp.2
    have := card_pos.mpr hm
    have := card_pos.mpr hn
    have ho : o = .A := by
      by_contra no
      rw [marks,if_neg no,card_union_of_disjoint h.disMN] at sz
      omega
    rw [marks,if_pos ho] at sz
    obtain ⟨m,em⟩ := card_eq_one.mp sz
    have mm : m ∈ M := em.symm ▸ mem_singleton_self _
    have marked : m ∈ marks o M N := by rw [marks,if_pos ho]; exact mm
    have deg := (pp.1.ends m marked).2
    rw [h.deg (h.left mm),if_pos ⟨hj,mm⟩] at deg
    have pl := h.one_port hj sz hn hp
    have pr := h.flip.one_port hj (by omega) hm (by rwa [union_comm R])
    have ls : L.card = 1 := by
      by_contra ns
      have := card_pos.mpr hl
      have := card_pos.mpr (pl.line.1.neighbor (h.left mm) (by omega))
      omega
    exact ⟨ho,⟨pl,ls⟩,pr⟩
  · rintro ⟨ho,⟨pl,ls⟩,pr⟩
    have hj : o ≠ .U := by simp [ho]
    have hp := h.line_join hj pl.1 pr.1 pl.2 (.inl pr.2)
    rw [marks,if_pos ho]
    obtain ⟨m,em⟩ := card_eq_one.mp pl.2
    have mm : m ∈ M := em.symm ▸ mem_singleton_self _
    rw [em]
    refine port_of_end hp.1 hp.2.1 ⟨mem_union_left _ (h.left mm),?_⟩
    rw [h.deg (h.left mm),if_pos ⟨hj,mm⟩, singleton_degree (h.left mm) ls,pr.2]

theorem classify_union :
    classify G (L ∪ R) (marks o M N) =
      delta o (classify G L M) (classify G R N) := by
  by_cases er : R = ∅
  · have en : N = ∅ := Subset.antisymm (by rw [← er]; exact h.right) (empty_subset _)
    simp [er,en,marks,delta,classify]
  have hr := nonempty_iff_ne_empty.mpr er
  have sr : classify G R N ≠ E := by simpa
  by_cases el : L = ∅
  · have em : M = ∅ := Subset.antisymm (by rw [← el]; exact h.left) (empty_subset _)
    rw [delta,if_neg sr,if_pos (classify_empty.mpr el),el,em,empty_union,marks]
    split_ifs <;> simp_all [classify_drop hr (M := N)]
  have hl := nonempty_iff_ne_empty.mpr el
  have sl : classify G L M ≠ E := by simpa
  simp only [delta,if_neg sr,if_neg sl,← h.dual hl hr,← h.port_cases hl hr,← h.paths hl hr]
  have sz : (L ∪ R).card ≠ 1 := by
    rw [card_union_of_disjoint h.dis]
    have := card_pos.mpr hl
    have := card_pos.mpr hr
    omega
  generalize marks o M N = B
  have he := (hl.mono (subset_union_left (s₂ := R))).ne_empty
  have nd : Duo G (L ∪ R) B → ¬Port G (L ∪ R) B := fun d p ↦ d.not_conn p.line.1
  unfold classify
  split_ifs <;> simp_all

end Cut
#print axioms Cut.classify_union
#print axioms literal_table
