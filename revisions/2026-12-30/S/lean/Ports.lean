import PathGeometry

namespace Path103.Geometry
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {G : SimpleGraph V} {X Y M : Finset V} {a b c : V}

def Free (G : SimpleGraph V) (X M : Finset V) : Prop :=
  ∃ x ∈ X, (nbr G X x).card + (if x ∈ M then 1 else 0) ≤ 1

structure Ready (G : SimpleGraph V) (X M : Finset V) : Prop where
  anchor : Anchored G X M
  thin : Thin G X
  ends : ∀ m ∈ M, EndAt G X m
  free : Free G X M

def Port (G : SimpleGraph V) (X M : Finset V) : Prop := Ready G X M ∧ M.card = 1
def Duo (G : SimpleGraph V) (X M : Finset V) : Prop := Ready G X M ∧ M.card = 2

theorem ClosedOn.neg {p : V → Prop} (hp : ClosedOn G X p) : ClosedOn G X (fun v ↦ ¬ p v) :=
  fun _ hx _ hy e hny py ↦ hny (hp hy hx e.symm py)

theorem Anchored.conn (h : Anchored G X {a}) : Conn G X := by
  intro p hp x hx px y hy
  have pa : p a := by
    by_contra hn
    exact (h _ hp.neg (by simpa using hn) x hx) px
  exact h _ hp (by simpa using pa) y hy

theorem Anchored.nonempty (h : Anchored G X M) (hx : X.Nonempty) : M.Nonempty := by
  by_contra hn
  obtain ⟨x,hx⟩ := hx
  exact h (fun _ ↦ False) (by intro x hx y hy e h; exact h)
    (fun y hy ↦ hn ⟨y,hy⟩) x hx

theorem Port.line (h : Port G X M) : Line G X := by
  obtain ⟨a,rfl⟩ := card_eq_one.mp h.2
  exact ⟨h.1.anchor.conn,h.1.thin,a,h.1.ends a (by simp)⟩

theorem port_of_end (hc : Conn G X) (ht : Thin G X) (ha : EndAt G X a) :
    Port G X {a} := by
  refine ⟨⟨fun _ hp h ↦ hc _ hp a ha.1 (h a (by simp)), ht, by simpa using ha, ?_⟩, by simp⟩
  by_cases hX : X.card ≤ 1
  · have := only ha.1 hX
    subst X
    exact ⟨a, by simp, by simp [nbr]⟩
  obtain ⟨f,t,hf⟩ := trace_from hc ht ha
  have hl : X.card - 1 < X.card := by omega
  have hn : f (X.card - 1) ≠ a := by
    intro e
    have := t.inj _ hl 0 (by omega) (e.trans hf.symm)
    omega
  refine ⟨_,t.mem _ hl,?_⟩
  simpa [hn] using ((t.ends _ hl).mpr (by omega)).2

theorem Duo.not_conn (h : Duo G X M) : ¬Conn G X := by
  intro hc
  obtain ⟨a,b,hn,rfl⟩ := card_eq_two.mp h.2
  have ha := h.1.ends a (by simp)
  have hb := h.1.ends b (by simp)
  obtain ⟨f,t,hf⟩ := trace_from hc h.1.thin ha
  obtain ⟨i,hi,ei⟩ := t.hit hb.1
  have ni : i ≠ 0 := fun e ↦ hn (hf.symm.trans ((congrArg f e.symm).trans ei))
  have ilast := (t.ends _ hi).mp (ei.symm ▸ hb)
  obtain ⟨x,hx,hfree⟩ := h.1.free
  obtain ⟨j,hj,ej⟩ := t.hit hx
  have je := (t.ends _ hj).mp (show EndAt G X (f j) by rw [ej]; exact ⟨hx,by omega⟩)
  have mem : x ∈ ({a,b} : Finset V) := by
    rcases je with eq | eq
    · rw [← ej,eq,hf]; simp
    · rw [← ej, show j = i by omega,ei]; simp
  rw [if_pos mem] at hfree
  have := card_pos.mpr (hc.neighbor hx (by omega))
  omega

inductive State where
  | E | S | P | D | F | X
  deriving DecidableEq, Repr

inductive Op where
  | U | J | A
  deriving DecidableEq, Repr

open State

def accept (q : State) : Prop := q = S ∨ q = P ∨ q = F

def isPort (q : State) : Prop := q = S ∨ q = P

def classify (G : SimpleGraph V) (X M : Finset V) : State :=
  if X = ∅ then .E
  else if Port G X M then (if X.card = 1 then .S else .P)
  else if Duo G X M then .D
  else if Line G X then .F else .X

theorem Line.nonempty (h : Line G X) : X.Nonempty :=
  let ⟨_,_,x,hx⟩ := h
  ⟨x,hx.1⟩

theorem Duo.nonempty (h : Duo G X M) : X.Nonempty :=
  let ⟨x,hx,_⟩ := h.1.free
  ⟨x,hx⟩

@[simp] theorem classify_empty : classify G X M = .E ↔ X = ∅ := by
  unfold classify
  split_ifs <;> simp_all

@[simp] theorem classify_port : isPort (classify G X M) ↔ Port G X M := by
  have h : Port G X M → X ≠ ∅ := fun h ↦ h.line.nonempty.ne_empty
  unfold classify isPort
  split_ifs <;> simp_all

@[simp] theorem classify_single : classify G X M = .S ↔ Port G X M ∧ X.card = 1 := by
  have h : Port G X M → X ≠ ∅ := fun h ↦ h.line.nonempty.ne_empty
  unfold classify
  split_ifs <;> simp_all

@[simp] theorem classify_duo : classify G X M = .D ↔ Duo G X M := by
  have h : Duo G X M → X ≠ ∅ := fun h ↦ h.nonempty.ne_empty
  have hn : Port G X M → ¬Duo G X M := fun p d ↦ d.not_conn p.line.1
  unfold classify
  split_ifs <;> simp_all

@[simp] theorem classify_line : accept (classify G X M) ↔ Line G X := by
  have he : Line G X → X ≠ ∅ := fun h ↦ h.nonempty.ne_empty
  have hp : Port G X M → Line G X := fun h ↦ h.line
  have hd : Duo G X M → ¬Line G X := fun d l ↦ d.not_conn l.1
  unfold classify accept
  split_ifs <;> simp_all

theorem root_accept : accept (classify G X M) ↔ IsInducedPathSet G X :=
  classify_line.trans line_iff

theorem classify_leaf : classify G {a} {a} = .S := by
  rw [classify_single]
  refine ⟨port_of_end ?_ ?_ ?_,by simp⟩
  · simp [Conn]
  · simp [Thin,nbr,filter_singleton]
  · simp [EndAt,nbr,filter_singleton]

#print axioms root_accept
#print axioms classify_leaf
#print axioms Duo.not_conn
