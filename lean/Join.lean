import Cut

namespace Path103.Geometry
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {G : SimpleGraph V} {L R M N : Finset V} {a b : V}
  {j : Prop}

theorem Conn.anchor {B : Finset V} (h : Conn G L) (hb : B.Nonempty) (hs : B ⊆ L) :
    Anchored G L B := by
  obtain ⟨b,hb⟩ := hb
  exact fun p hp hM ↦ h p hp b (hs hb) (hM b hb)

theorem singleton_degree (ha : a ∈ L) (h : L.card = 1) : (nbr G L a).card = 0 := by
  rw [only ha h.le]
  simp [nbr,filter_singleton]

theorem Anchored.isolated (ha : Anchored G L M)
    (hz : ∀ x ∈ M, (nbr G L x).card = 0) : L ⊆ M := by
  intro x hx
  refine ha (· ∈ M) ?_ (fun _ hm ↦ hm) x hx
  intro u _ v hv e um
  have hp := card_pos.mpr (show (nbr G L u).Nonempty from ⟨v,mem_nbr.mpr ⟨hv,e⟩⟩)
  exact (Nat.ne_of_gt hp (hz u um)).elim

namespace Cut
variable (h : Cut G L R M N j)
include h

theorem cap (hj : j) (hn : N.Nonempty) (ht : Thin G (L ∪ R)) : M.card ≤ 2 := by
  obtain ⟨n,hN⟩ := hn
  have d := ht n (mem_union_right _ (h.right hN))
  rw [h.degg (h.right hN), if_pos ⟨hj,hN⟩] at d
  omega

theorem restrict_thin (ht : Thin G (L ∪ R)) : Thin G L := by
  intro x hx
  have d := ht x (mem_union_left _ hx)
  rw [h.deg hx] at d
  omega

theorem mark_ends (hj : j) (hn : N.Nonempty) (ht : Thin G (L ∪ R)) :
    ∀ x ∈ M, EndAt G L x := by
  intro x hx
  have d := ht x (mem_union_left _ (h.left hx))
  rw [h.deg (h.left hx), if_pos ⟨hj,hx⟩] at d
  have := card_pos.mpr hn
  exact ⟨h.left hx, by omega⟩

theorem mark_anchor (hm : M.Nonempty) (hc : Conn G (L ∪ R)) : Anchored G L M :=
  h.child_anchor (hc.anchor (hm.mono (subset_union_left (s₂ := N)))
    (union_subset_union h.left h.right))

theorem all_marked (hj : j) (hm : M.Nonempty) (hn : N.card = 2)
    (hc : Conn G (L ∪ R)) (ht : Thin G (L ∪ R)) :
    L = M := by
  refine Subset.antisymm ((h.mark_anchor hm hc).isolated ?_) h.left
  intro x hx
  have d := ht x (mem_union_left _ (h.left hx))
  rw [h.deg (h.left hx), if_pos ⟨hj,hx⟩,hn] at d
  omega

theorem no_end (hj : j) (hm : M.Nonempty) (hn : N.card = 2)
    (hc : Conn G (L ∪ R)) (ht : Thin G (L ∪ R))
    (hx : a ∈ L) (he : EndAt G (L ∪ R) a) : False := by
  have ha : a ∈ M := h.all_marked hj hm hn hc ht ▸ hx
  have d := he.2
  rw [h.deg hx, if_pos ⟨hj,ha⟩, hn] at d
  omega

theorem one_side (hj : j) (hm : M.Nonempty) (hn : N.Nonempty)
    (hp : Line G (L ∪ R)) : M.card = 1 ∨ N.card = 1 := by
  obtain ⟨hc,ht,x,hx⟩ := hp
  have hmc := h.cap hj hn ht
  have hnc := h.flip.cap hj hm (by rwa [union_comm R])
  have := card_pos.mpr hm
  have := card_pos.mpr hn
  rcases mem_union.mp hx.1 with xl | xr
  · have : N.card ≠ 2 := fun e ↦ h.no_end hj hm e hc ht xl hx
    omega
  · have : M.card ≠ 2 := fun e ↦ h.flip.no_end hj hn e (by rwa [union_comm R])
      (by rwa [union_comm R]) xr (by rwa [union_comm R])
    omega

theorem one_port (hj : j) (hm : M.card = 1) (hn : N.Nonempty)
    (hp : Line G (L ∪ R)) : Port G L M := by
  obtain ⟨m,rfl⟩ := card_eq_one.mp hm
  exact port_of_end (h.mark_anchor (singleton_nonempty _) hp.1).conn
    (h.restrict_thin hp.2.1) (h.mark_ends hj hn hp.2.1 m (by simp))

theorem two_duo (hj : j) (hm : M.card = 2) (hn : N.card = 1)
    (hp : Line G (L ∪ R)) : Duo G L M ∧ R.card = 1 := by
  have hm' := card_pos.mp (show 0 < M.card by omega)
  have hn' := card_pos.mp (show 0 < N.card by omega)
  obtain ⟨hc,ht,x,hx⟩ := hp
  have hc' : Conn G (R ∪ L) := by rwa [union_comm]
  have ht' : Thin G (R ∪ L) := by rwa [union_comm]
  have xl : x ∈ L := (mem_union.mp hx.1).resolve_right (fun xr ↦
    h.flip.no_end hj hn' hm hc' ht' xr (by rwa [union_comm R]))
  refine ⟨⟨⟨h.mark_anchor hm' hc,h.restrict_thin ht,h.mark_ends hj hn' ht,
    x,xl,?_⟩,hm⟩,by rw [h.flip.all_marked hj hn' hm hc' ht',hn]⟩
  simpa [h.deg xl,hj,hn] using hx.2

theorem degree_join (hr : Ready G L M)
    (hn : N.card = 1 ∨ (N.card = 2 ∧ L.card = 1)) :
    ∀ x ∈ L, (nbr G (L ∪ R) x).card ≤ 2 := by
  intro x hx
  rw [h.deg hx]
  split_ifs with hxm
  · have := (hr.ends x hxm.2).2
    rcases hn with hn | ⟨hn,hl⟩
    · omega
    · rw [singleton_degree hx hl]; omega
  · simpa using hr.thin x hx

theorem line_join (hj : j) (hl : Ready G L M) (hr : Ready G R N)
    (hm : M.card = 1) (hn : N.card = 1 ∨ (N.card = 2 ∧ L.card = 1)) :
    Line G (L ∪ R) := by
  have mn := card_pos.mp (show 0 < M.card by omega)
  have nn := card_pos.mp (show 0 < N.card by omega)
  refine ⟨h.connect hj mn nn (anchor_join hl.anchor hr.anchor),?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with xl | xr
    · exact h.degree_join hl hn x xl
    · rw [union_comm]
      exact h.flip.degree_join hr (.inl hm) x xr
  · obtain ⟨x,hx,hf⟩ := hr.free
    exact ⟨x, mem_union_right _ hx, by simpa [h.degg hx,hj,hm] using hf⟩

theorem line_cases (hj : j) (hm : M.Nonempty) (hn : N.Nonempty) :
    Line G (L ∪ R) ↔
      (Port G L M ∧ Port G R N) ∨
      (Port G L M ∧ L.card = 1 ∧ Duo G R N) ∨
      (Duo G L M ∧ Port G R N ∧ R.card = 1) := by
  constructor
  · intro hp
    have hp' : Line G (R ∪ L) := by rwa [union_comm]
    have hmc := h.cap hj hn hp.2.1
    have hnc := h.flip.cap hj hm hp'.2.1
    have := card_pos.mpr hm
    have := card_pos.mpr hn
    by_cases em : M.card = 1
    · have pl := h.one_port hj em hn hp
      by_cases en : N.card = 1
      · exact .inl ⟨pl,h.flip.one_port hj en hm hp'⟩
      obtain ⟨dr,ls⟩ := h.flip.two_duo hj (by omega) em hp'
      exact .inr (.inl ⟨pl,ls,dr⟩)
    have en := (h.one_side hj hm hn hp).resolve_left em
    obtain ⟨dl,rs⟩ := h.two_duo hj (by omega) en hp
    exact .inr (.inr ⟨dl,h.flip.one_port hj en hm hp',rs⟩)
  · rintro (⟨pl,pr⟩ | ⟨pl,ls,dr⟩ | ⟨dl,pr,rs⟩)
    · exact h.line_join hj pl.1 pr.1 pl.2 (.inl pr.2)
    · exact h.line_join hj pl.1 dr.1 pl.2 (.inr ⟨dr.2,ls⟩)
    · rw [union_comm]
      exact h.flip.line_join hj pr.1 dl.1 pr.2 (.inr ⟨dl.2,rs⟩)

end Cut
#print axioms Cut.line_cases
