import Transition

namespace Path103.Geometry
open Finset State
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {T B : Finset V}

/-- A traversal and its distinguished end. The traversal is only a witness. -/
def EndPath (G : SimpleGraph V) (T B : Finset V) : Prop :=
  ∃ a, B = {a} ∧ ∃ f, Trace G T f ∧ 0 < T.card ∧ f 0 = a

theorem port_iff : Port G T B ↔ EndPath G T B := by
  constructor
  · intro h
    obtain ⟨a,rfl⟩ := card_eq_one.mp h.2
    obtain ⟨f,t,e⟩ := trace_from h.line.1 h.line.2.1 (h.1.ends a (by simp))
    exact ⟨a,rfl,f,t,card_pos.mpr h.line.nonempty,e⟩
  · rintro ⟨a,rfl,f,t,hp,rfl⟩
    exact port_of_end t.conn t.thin ((t.ends _ hp).mpr (.inl rfl))

theorem EndPath.nonempty (h : EndPath G T B) : T.Nonempty := (port_iff.mpr h).line.nonempty

theorem EndPath.subset (h : EndPath G T B) : B ⊆ T :=
  fun x hx ↦ ((port_iff.mpr h).1.ends x hx).1

/-- Two components with one marked end each. No order of arms is retained. -/
def TwoArms (G : SimpleGraph V) (T B : Finset V) : Prop :=
  ∃ L R M N, T = L ∪ R ∧ B = M ∪ N ∧ Disjoint L R ∧
    (∀ x ∈ L, ∀ y ∈ R, ¬G.Adj x y) ∧ EndPath G L M ∧ EndPath G R N

theorem duo_iff : Duo G T B ↔ TwoArms G T B := by
  constructor
  · intro h
    have hn := h.not_conn
    unfold Conn at hn
    push Not at hn
    obtain ⟨p,hp,a,ha,pa,b,hb,pb⟩ := hn
    let L := T.filter p
    let R := T.filter (fun v ↦ ¬p v)
    let M := B.filter p
    let N := B.filter (fun v ↦ ¬p v)
    have et : T = L ∪ R := by ext; simp [L,R]; tauto
    have eb : B = M ∪ N := by ext; simp [M,N]; tauto
    have hd : Disjoint L R := by
      exact disjoint_left.mpr fun _ hl hr ↦ (mem_filter.mp hr).2 (mem_filter.mp hl).2
    have no : ∀ x ∈ L, ∀ y ∈ R, ¬G.Adj x y := by
      intro x hx y hy e
      obtain ⟨xt,xp⟩ := mem_filter.mp hx
      obtain ⟨yt,yp⟩ := mem_filter.mp hy
      exact yp (hp xt yt e xp)
    have sb : B ⊆ T := fun x hx ↦ (h.1.ends x hx).1
    have cut : Cut G L R M N False :=
      ⟨hd,filter_subset_filter _ sb,filter_subset_filter _ sb,
        fun x hx y hy ↦ by simp [no x hx y hy]⟩
    have hl : L.Nonempty := ⟨a,mem_filter.mpr ⟨ha,pa⟩⟩
    have hr : R.Nonempty := ⟨b,mem_filter.mpr ⟨hb,pb⟩⟩
    obtain ⟨pl,pr⟩ := (cut.nojoin_duo id hl hr).mp (by rw [← et,← eb]; exact h)
    exact ⟨L,R,M,N,et,eb,hd,no,port_iff.mp pl,port_iff.mp pr⟩
  · rintro ⟨L,R,M,N,rfl,rfl,hd,no,hl,hr⟩
    have cut : Cut G L R M N False :=
      ⟨hd,hl.subset,hr.subset,fun x hx y hy ↦ by simp [no x hx y hy]⟩
    exact (cut.nojoin_duo id hl.nonempty hr.nonempty).mpr ⟨port_iff.mpr hl,port_iff.mpr hr⟩

theorem state_meaning :
    (classify G T B = E ↔ T = ∅) ∧
    (classify G T B = S ↔ EndPath G T B ∧ T.card = 1) ∧
    (classify G T B = P ↔ EndPath G T B ∧ 2 ≤ T.card) ∧
    (classify G T B = D ↔ TwoArms G T B) ∧
    (classify G T B = F ↔ IsInducedPathSet G T ∧ ¬EndPath G T B) ∧
    (classify G T B = X ↔ T ≠ ∅ ∧ ¬IsInducedPathSet G T ∧ ¬TwoArms G T B) := by
  have ep : EndPath G T B ↔ isPort (classify G T B) := port_iff.symm.trans classify_port.symm
  have du : TwoArms G T B ↔ classify G T B = D := duo_iff.symm.trans classify_duo.symm
  have ip : IsInducedPathSet G T ↔ accept (classify G T B) := root_accept.symm
  have sm : classify G T B = S ↔ EndPath G T B ∧ T.card = 1 := by
    rw [classify_single,port_iff]
  refine ⟨classify_empty,sm,?_,du.symm,?_,?_⟩
  · constructor
    · intro h
      have he := ep.mpr (.inr h)
      have hn : T.card ≠ 1 := fun e ↦ State.noConfusion (h.symm.trans (sm.mpr ⟨he,e⟩))
      have := card_pos.mpr he.nonempty
      exact ⟨he,by omega⟩
    · rintro ⟨he,size⟩
      exact (ep.mp he).resolve_left fun hs ↦ by have := (sm.mp hs).2; omega
  · rw [ep,ip]
    cases classify G T B <;> simp [isPort,accept]
  · rw [ip,du,ne_eq,← classify_empty (G := G) (M := B)]
    cases classify G T B <;> simp [accept]

#print axioms state_meaning
