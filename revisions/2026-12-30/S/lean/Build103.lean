import Prune103

namespace Path103.Tree
open Geometry Finset Five
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {X L R M N : Finset V}
  {x y : V} {o : Op} {j : Prop}

/-- A replacement for one leaf. Only twins inherit outside adjacency. -/
structure Rule (G : SimpleGraph V) (X : Finset V) (x y : V) (o : Op) : Prop where
  edge : G.Adj y x ↔ o ≠ .U
  rest : ∀ z ∈ X, z ≠ y → (G.Adj x z ↔ o ≠ .A ∧ G.Adj y z)

variable [DecidableEq V]

theorem rule (p : Pair G X x y) : ∃ o, Rule G (X.erase x) x y o := by
  rcases p with twins|⟨e,l⟩
  · by_cases e : G.Adj y x
    · exact ⟨.J,⟨by simp [e],fun z hz h => by
        simpa using twins z (mem_erase.mp hz).2 (mem_erase.mp hz).1 h⟩⟩
    · exact ⟨.U,⟨by simp [e],fun z hz h => by
        simpa using twins z (mem_erase.mp hz).2 (mem_erase.mp hz).1 h⟩⟩
  · exact ⟨.A, ⟨by simp [e.symm],fun z hz h => by simp [l z (mem_erase.mp hz).2 h]⟩⟩

noncomputable def grow (o : Op) (x y : V) (M : Finset V) :=
  if o ≠ .A ∧ y ∈ M then insert x M else M

theorem growing {z : V} : z ∈ grow o x y M ↔ z ∈ M ∨ z = x ∧ o ≠ .A ∧ y ∈ M := by
  unfold grow
  split_ifs
  · rw [mem_insert]; tauto
  · tauto

theorem add_cut (h : Cut G L R M N j) (hy : y ∈ L) (xl : x ∉ L) (xr : x ∉ R)
    (rel : ∀ z ∈ R, z ≠ y → (G.Adj x z ↔ o ≠ .A ∧ G.Adj y z)) :
    Cut G (insert x L) R (grow o x y M) N j := by
  refine ⟨by simpa [xr] using h.dis,?_,h.right,?_⟩
  · intro z hz
    rcases growing.mp hz with u|⟨rfl,_⟩
    · exact mem_insert_of_mem (h.left u)
    · exact mem_insert_self _ _
  intro u hu z hz
  rw [growing]
  rcases mem_insert.mp hu with rfl|hu
  · have zy : z ≠ y := fun e => disjoint_left.mp h.dis hy (e ▸ hz)
    have no : u ∉ M := fun e => xl (h.left e)
    rw [rel z hz zy,h.edge hy hz]
    tauto
  · have ne := ne_of_mem_of_not_mem hu xl
    simp [ne,h.edge hu hz]

def graft (x y : V) (o : Op) : Expr V → Expr V
  | .leaf v => if v = y then .node o (.leaf v) (.leaf x) else .leaf v
  | .node p l r => .node p (graft x y o l) (graft x y o r)

theorem unchanged {d : Expr V} (no : y ∉ d.vertices) : graft x y o d = d := by
  induction d with
  | leaf v => simp [Expr.vertices] at no; simp [graft,Ne.symm no]
  | node p l r il ir =>
    simp [Expr.vertices] at no
    rw [graft,il no.1,ir no.2]

theorem insert_rule (rel : Rule G X x y o) (d : Expr V) (hd : Expr.Legal G d)
    (sub : d.vertices ⊆ X) (hy : y ∈ d.vertices) (no : x ∉ d.vertices) :
    Expr.Legal G (graft x y o d) ∧ (graft x y o d).vertices = insert x d.vertices ∧
    (graft x y o d).active = grow o x y d.active := by
  induction d with
  | leaf v =>
    simp only [Expr.vertices,mem_singleton] at hy no
    subst v
    rw [graft,if_pos rfl]
    refine ⟨⟨trivial,trivial,⟨?_,Subset.rfl,Subset.rfl,?_⟩⟩,?_,?_⟩
    · simp [Expr.vertices,Ne.symm no]
    · intro i hi k hk
      simp only [Expr.vertices,mem_singleton] at hi hk
      subst i k
      simp [Expr.active,rel.edge]
    · ext z
      simp [Expr.vertices,or_comm]
    · ext z
      cases o <;> simp [Expr.active,marks,growing,or_comm]
  | node p l r il ir =>
    obtain ⟨hl,hr,cut⟩ := hd
    simp only [Expr.vertices,mem_union] at hy no
    have xl := fun h => no (.inl h)
    have xr := fun h => no (.inr h)
    have sl : l.vertices ⊆ X := fun _ h => sub (by simp [Expr.vertices,h])
    have sr : r.vertices ⊆ X := fun _ h => sub (by simp [Expr.vertices,h])
    rw [graft]
    rcases hy with hy|hy
    · have ny := disjoint_left.mp cut.dis hy
      have na : y ∉ r.active := fun h => ny (cut.right h)
      obtain ⟨gl,vl,al⟩ := il hl sl hy xl
      rw [unchanged ny]
      refine ⟨⟨gl,hr,?_⟩,?_,?_⟩
      · rw [vl,al]
        exact add_cut cut hy xl xr (fun z hz => rel.rest z (sr hz))
      · ext z
        simp [Expr.vertices,vl,or_assoc]
      · ext z
        cases p <;> simp only [Expr.active,marks] <;>
          simp [growing,na,al,or_assoc,or_comm]
    · have ny := disjoint_left.mp cut.dis.symm hy
      have na : y ∉ l.active := fun h => ny (cut.left h)
      obtain ⟨gr,vr,ar⟩ := ir hr sr hy xr
      rw [unchanged ny]
      refine ⟨⟨hl,gr,?_⟩,?_,?_⟩
      · rw [vr,ar]
        exact (add_cut cut.flip hy xr xl (fun z hz => rel.rest z (sl hz))).flip
      · ext z
        simp [Expr.vertices,vr,or_left_comm]
      · ext z
        cases p <;> simp only [Expr.active,marks] <;>
          simp [growing,na,ar,or_left_comm,or_comm]

/-- Reduction works inside *any* nonempty subset of the original graph. -/
theorem build (dh : DH G) (X : Finset V) (ne : X.Nonempty) :
    ∃ d : Expr V, Expr.Legal G d ∧ d.vertices = X := by
  by_cases size : X.card ≤ 1
  · obtain ⟨v,hv⟩ := ne
    exact ⟨.leaf v,trivial,(only hv size).symm⟩
  obtain ⟨x,hx,y,hy,diff,p⟩ := prune dh (lt_of_not_ge size)
  obtain ⟨o,q⟩ := rule p
  have yr : y ∈ X.erase x := mem_erase.mpr ⟨diff.symm,hy⟩
  obtain ⟨d,hd,eq⟩ := build dh (X.erase x) ⟨y,yr⟩
  obtain ⟨g,h,_⟩ := insert_rule q d hd eq.subset (eq.symm ▸ yr) (by rw [eq]; simp)
  exact ⟨_,g,by rw [h,eq,insert_erase hx]⟩
termination_by X.card
decreasing_by exact card_erase_lt_of_mem hx

theorem available [Fintype V] (dh : DH G) (pos : 0 < Fintype.card V) :
    ∃ d : Expr V, Supplied G d ∧ d.nodes = 2 * Fintype.card V - 1 := by
  obtain ⟨d,l,e⟩ := build dh univ (card_pos.mp (by simpa using pos))
  have all : ∀ v, v ∈ d.vertices := by simp [e]
  exact ⟨d,supplied_iff.mpr ⟨l,all⟩,Expr.size l all⟩

open Five.Binary in
theorem named {n : ℕ} (pos : 0 < n) {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (dh : DH H) {names : Fin n → Bits} (hin : Function.Injective names) :
    ∃ d : Expr (Fin n), Supplied H d ∧
      decode (encode names (matrix H) d) = some (output d) ∧
      (∀ k u s c, ((k,u,s),c) ∈ output d ↔ k ≤ n ∧ u ≤ n ∧ s ≤ u ∧
        c = count (IsometricSet H) k u s) := by
  obtain ⟨d,hd,_⟩ := available dh (by simpa using pos)
  obtain ⟨_,h,t,_⟩ := binary_contract hin hd
  exact ⟨d,hd,h,fun k u s c => by rw [same_cells dh]; exact t k u s c⟩

end Path103.Tree
