import Ports

namespace Path103.Geometry
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {G : SimpleGraph V} {L R M N : Finset V} {a b : V}
  {j : Prop}

structure Cut (G : SimpleGraph V) (L R M N : Finset V) (j : Prop) : Prop where
  dis : Disjoint L R
  left : M ⊆ L
  right : N ⊆ R
  edge : ∀ ⦃x⦄, x ∈ L → ∀ ⦃y⦄, y ∈ R → (G.Adj x y ↔ j ∧ x ∈ M ∧ y ∈ N)

namespace Cut
variable (h : Cut G L R M N j)
include h

theorem flip : Cut G R L N M j := by
  refine ⟨h.dis.symm,h.right,h.left,?_⟩
  intro y hy x hx
  rw [SimpleGraph.adj_comm,h.edge hx hy]; tauto

theorem disMN : Disjoint M N := h.dis.mono h.left h.right

theorem deg (ha : a ∈ L) :
    (nbr G (L ∪ R) a).card = (nbr G L a).card +
      (if j ∧ a ∈ M then N.card else 0) := by
  have he : nbr G (L ∪ R) a = nbr G L a ∪ (if j ∧ a ∈ M then N else ∅) := by
    ext y
    simp only [mem_nbr,mem_union]
    by_cases hy : y ∈ R
    · rw [h.edge ha hy]
      split_ifs <;> simp_all
    · have hn : y ∉ N := fun e ↦ hy (h.right e)
      split_ifs <;> simp [hy,hn]
  rw [he,card_union_of_disjoint]
  · split_ifs <;> simp
  · refine h.dis.mono (filter_subset _ _) ?_
    split_ifs
    · exact h.right
    · exact empty_subset _

theorem degg (ha : a ∈ R) :
    (nbr G (L ∪ R) a).card = (nbr G R a).card +
      (if j ∧ a ∈ N then M.card else 0) := by
  rw [union_comm]
  exact h.flip.deg ha

theorem child_anchor (hp : Anchored G (L ∪ R) (M ∪ N)) : Anchored G L M := by
  intro p hs hm x hx
  let q := fun v ↦ v ∈ L → p v
  have hq : ClosedOn G (L ∪ R) q := by
    intro u hu v _ e qu hv
    rcases mem_union.mp hu with ul | ur
    · exact hs ul hv e (qu ul)
    · exact hm v ((h.edge hv ur).mp e.symm).2.1
  refine hp q hq ?_ x (mem_union_left _ hx) hx
  intro v hv vl
  rcases mem_union.mp hv with vm | vn
  · exact hm v vm
  · exact (disjoint_left.mp h.dis vl (h.right vn)).elim

theorem child_anchor_r (hp : Anchored G (L ∪ R) (M ∪ N)) : Anchored G R N :=
  h.flip.child_anchor (by rwa [union_comm R,union_comm N])

omit h in
theorem anchor_join (hl : Anchored G L M) (hr : Anchored G R N) :
    Anchored G (L ∪ R) (M ∪ N) := by
  intro p hs hm x hx
  rcases mem_union.mp hx with xl | xr
  · exact hl p (fun _ hu _ hv ↦ hs (mem_union_left _ hu) (mem_union_left _ hv))
      (fun y hy ↦ hm y (mem_union_left _ hy)) _ xl
  · exact hr p (fun _ hu _ hv ↦ hs (mem_union_right _ hu) (mem_union_right _ hv))
      (fun y hy ↦ hm y (mem_union_right _ hy)) _ xr

theorem connect (hj : j) (hm : M.Nonempty) (hn : N.Nonempty)
    (ha : Anchored G (L ∪ R) (M ∪ N)) : Conn G (L ∪ R) := by
  obtain ⟨m,mm⟩ := hm
  obtain ⟨n,nn⟩ := hn
  intro p hs x hx px y hy
  have expand : ∀ p : V → Prop, ClosedOn G (L ∪ R) p → p m → ∀ z ∈ M ∪ N, p z := by
    intro q hq qm z hz
    have toN : ∀ z ∈ N, q z := fun z zn ↦
      hq (mem_union_left _ (h.left mm)) (mem_union_right _ (h.right zn))
        ((h.edge (h.left mm) (h.right zn)).mpr ⟨hj,mm,zn⟩) qm
    rcases mem_union.mp hz with zm | zn
    · exact hq (mem_union_right _ (h.right nn)) (mem_union_left _ (h.left zm))
        ((h.edge (h.left zm) (h.right nn)).mpr ⟨hj,zm,nn⟩).symm (toN n nn)
    · exact toN z zn
  have pm : p m := by
    by_contra hnm
    exact ha _ hs.neg (expand _ hs.neg hnm) x hx px
  exact ha p hs (expand p hs pm) y hy

theorem no_duo (hj : j) (hm : M.Nonempty) (hn : N.Nonempty)
    {B : Finset V} (hB : B ⊆ M ∪ N) : ¬ Duo G (L ∪ R) B := by
  intro hd
  apply hd.not_conn
  exact h.connect hj hm hn (fun p hs hb ↦ hd.1.anchor p hs (fun z hz ↦ hb z (hB hz)))

theorem no_conn (hl : L.Nonempty) (hr : R.Nonempty)
    (none : ¬ (j ∧ M.Nonempty ∧ N.Nonempty)) : ¬ Conn G (L ∪ R) := by
  obtain ⟨x,hx⟩ := hl
  obtain ⟨y,hy⟩ := hr
  intro hc
  have hs : ClosedOn G (L ∪ R) (· ∈ L) := by
    intro u _ v hv e hu
    rcases mem_union.mp hv with hv | hv
    · exact hv
    · obtain ⟨hj,hm,hn⟩ := (h.edge hu hv).mp e
      exact (none ⟨hj,⟨_,hm⟩,⟨_,hn⟩⟩).elim
  exact disjoint_left.mp h.dis (hc _ hs _ (mem_union_left _ hx) hx _ (mem_union_right _ hy)) hy

theorem nojoin_port (hd : Duo G (L ∪ R) (M ∪ N))
    (hl : L.Nonempty) (hr : R.Nonempty) : Port G L M := by
  have ha := h.child_anchor hd.1.anchor
  have lm := card_pos.mpr (ha.nonempty hl)
  have rn := card_pos.mpr ((h.child_anchor_r hd.1.anchor).nonempty hr)
  have size := hd.2
  rw [card_union_of_disjoint h.disMN] at size
  obtain ⟨m,eq⟩ := card_eq_one.mp (show M.card = 1 by omega)
  subst M
  have ml := h.left (mem_singleton_self m)
  have he := (hd.1.ends _ (mem_union_left _ (mem_singleton_self m))).2
  rw [h.deg ml] at he
  refine port_of_end ha.conn ?_ ⟨ml, by omega⟩
  intro x hx
  have ht := hd.1.thin _ (mem_union_left _ hx)
  rw [h.deg hx] at ht
  omega

theorem nojoin_duo (hj : ¬j) (hl : L.Nonempty) (hr : R.Nonempty) :
    Duo G (L ∪ R) (M ∪ N) ↔ Port G L M ∧ Port G R N := by
  constructor
  · intro hd
    exact ⟨h.nojoin_port hd hl hr,
      h.flip.nojoin_port (by rwa [union_comm R,union_comm N]) hr hl⟩
  rintro ⟨pl,pr⟩
  refine ⟨⟨anchor_join pl.1.anchor pr.1.anchor,?_,?_,?_⟩,?_⟩
  · intro x hx
    rcases mem_union.mp hx with xl | xr
    · simpa [h.deg xl,hj] using pl.1.thin x xl
    · simpa [h.degg xr,hj] using pr.1.thin x xr
  · intro x hx
    rcases mem_union.mp hx with xm | xn
    · exact ⟨mem_union_left _ (h.left xm),
        by simpa [h.deg (h.left xm),hj] using (pl.1.ends _ xm).2⟩
    · exact ⟨mem_union_right _ (h.right xn),
        by simpa [h.degg (h.right xn),hj] using (pr.1.ends _ xn).2⟩
  · obtain ⟨x,hx,hf⟩ := pl.1.free
    have hn : x ∉ N := fun e ↦ disjoint_left.mp h.dis hx (h.right e)
    exact ⟨x,mem_union_left _ hx,by simpa [h.deg hx,hj,hn] using hf⟩
  · rw [card_union_of_disjoint h.disMN, pl.2,pr.2]

end Cut
