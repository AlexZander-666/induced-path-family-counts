import NamedInput

/-! A distance statement for an induced graph, and its consequence for every
cell of the family table. No connectedness of the ambient graph is required. -/
namespace Path103.Tree
open Geometry Finset Five
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {X : Finset V} {a b c : V}

/-- A walk of exactly n edges, allowing repetitions. -/
inductive Steps (G : SimpleGraph V) (P : V → Prop) (a : V) : V → ℕ → Prop
  | start (ha : P a) : Steps G P a a 0
  | next {b c n} (prev : Steps G P a b n) (edge : G.Adj b c) (hc : P c) :
      Steps G P a c (n+1)

/-- Every ambient walk between two vertices of a connected induced subgraph
can be replaced inside it with no more edges. The opposite inequality is automatic. -/
def DH (G : SimpleGraph V) : Prop :=
  ∀ X : Finset V, Conn G X → ∀ a ∈ X, ∀ b ∈ X, ∀ n, Steps G (fun _ => True) a b n →
    ∃ m ≤ n, Steps G (· ∈ X) a b m

theorem inside (h : DH G) (hc : Conn G X) (ha : a ∈ X) (hb : b ∈ X)
    (ne : a ≠ b) (no : ¬G.Adj a b) (e : G.Adj a c) (f : G.Adj b c) :
    ∃ v ∈ X, G.Adj a v ∧ G.Adj b v := by
  obtain ⟨m,hm,w⟩ := h X hc a ha b hb 2 (.next (.next (.start trivial) e trivial) f.symm trivial)
  cases w with
  | start => exact (ne rfl).elim
  | next w e _ =>
    cases w with
    | start => exact (no e).elim
    | next w f hv =>
      cases w with
      | start => exact ⟨_,hv,f,e.symm⟩
      | next => omega

/-- Existence of a simple ordering, consecutive edges and shortest endpoints.
There is no condition on any nonconsecutive edge. -/
def IsometricSet (G : SimpleGraph V) (X : Finset V) : Prop :=
  ∃ (h : 0 < X.card) (e : Fin X.card ≃ X),
    (∀ i j, i.val + 1 = j.val → G.Adj (e i).val (e j).val) ∧
    ∀ n, Steps G (fun _ => True) (e ⟨0,h⟩).val
      (e ⟨X.card-1,by omega⟩).val n → X.card-1 ≤ n

theorem shortest_induced (H : IsometricSet G X) : IsInducedPathSet G X := by
  obtain ⟨h,e,edges,short⟩ := H
  let v := fun i => (e i).val
  let a := v ⟨0,h⟩
  have pre : ∀ (i : ℕ) (hi : i < X.card), Steps G (fun _ => True) a (v ⟨i,hi⟩) i := by
    intro i
    induction i with
    | zero => exact fun _ => .start trivial
    | succ i ih => exact fun hi => .next (ih (by omega)) (edges _ _ rfl) trivial
  have tail : ∀ (j : Fin X.card) (n : ℕ), Steps G (fun _ => True) a (v j) n → j.val ≤ n := by
    suffices aux : ∀ m (j : Fin X.card), X.card ≤ j.val + m → ∀ n,
        Steps G (fun _ => True) a (v j) n → j.val ≤ n from
      fun j => aux X.card j (by omega)
    intro m
    induction m with
    | zero => intro j h; omega
    | succ m ih =>
      intro j hj n w
      by_cases last : j.val = X.card-1
      · have eq : j = ⟨X.card-1,by omega⟩ := Fin.ext last
        rw [eq] at w
        rw [last]
        exact short n w
      let k : Fin X.card := ⟨j.val+1,by omega⟩
      have t := ih k (by simp only [k]; omega) (n+1) (.next w (edges _ _ rfl) trivial)
      exact Nat.le_of_succ_le_succ t
  refine ⟨card_pos.mp h,e,?_⟩
  intro i j
  constructor
  · intro adj
    have ij := tail j (i.val+1) (.next (pre i i.isLt) adj trivial)
    have ji := tail i (j.val+1) (.next (pre j j.isLt) adj.symm trivial)
    have ne : i.val ≠ j.val := fun eq => adj.ne (congrArg v (Fin.ext eq))
    omega
  · rintro (p|p)
    · exact edges i j p
    · exact (edges j i p).symm

theorem induced_shortest (h : DH G) (hp : IsInducedPathSet G X) : IsometricSet G X := by
  have hc := (line_iff.mpr hp).1
  obtain ⟨hx,e,ed⟩ := hp
  have pos := card_pos.mpr hx
  let i : Fin X.card := ⟨0,pos⟩
  let j : Fin X.card := ⟨X.card-1,by omega⟩
  refine ⟨pos,e,fun u v q => (ed u v).mpr (.inl q),?_⟩
  intro n w
  obtain ⟨m,hm,p⟩ := h X hc _ (e i).property _ (e j).property n w
  have bound : ∀ {v : V} {k}, Steps G (· ∈ X) (e i).val v k →
      ∃ t, (e t).val = v ∧ t.val ≤ k := by
    intro v k q
    induction q with
    | start => exact ⟨i,rfl,le_rfl⟩
    | @next b c k _ edge hc ih =>
      obtain ⟨t,ht,le⟩ := ih
      obtain ⟨u,hu⟩ := e.surjective ⟨c,hc⟩
      have he : (e u).val = c := congrArg Subtype.val hu
      rw [← ht,← he] at edge
      have := (ed _ _).mp edge
      exact ⟨u,he,by omega⟩
  obtain ⟨t,ht,le⟩ := bound p
  have eq : t = j := e.injective (Subtype.ext ht)
  subst t
  exact le.trans hm

theorem same_sets (h : DH G) : IsometricSet G = IsInducedPathSet G :=
  funext fun _ => propext ⟨shortest_induced,induced_shortest h⟩

noncomputable def count [Fintype V] [DecidableEq V] (P : Finset V → Prop) (k u s : ℕ) :=
  (univ.filter (fun T : Finset {X : Finset V // P X} =>
    T.card = k ∧ setProfile Subtype.val T = (u,s))).card

variable [Fintype V] [DecidableEq V]

theorem same_cells (h : DH G) (k u s : ℕ) :
    count (IsometricSet G) k u s = unorderedCount G k u s := by
  rw [same_sets h]
  rfl

theorem all_iso [DecidableRel G.Adj] (h : DH G) {d : Expr V} (hd : Supplied G d)
    (k u s c : ℕ) : ((k,u,s),c) ∈ output d ↔ k ≤ Fintype.card V ∧ u ≤ Fintype.card V ∧
      s ≤ u ∧ c = count (IsometricSet G) k u s := by
  rw [same_cells h]
  exact (supplied_output hd).2.2.2.2.1 k u s c
end Path103.Tree
