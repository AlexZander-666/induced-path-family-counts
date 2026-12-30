import Gate103
namespace Path103.Tree
open Geometry Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {X Y C : Finset V} {a b c d r x y : V}

def Pair (G : SimpleGraph V) (X : Finset V) (x y : V) : Prop :=
  Twins G X x y ∨ (G.Adj x y ∧ ∀ z ∈ X, z ≠ y → ¬G.Adj x z)

theorem lift_pair (hx : x ∈ C) (hy : y ∈ C) (out : r ∉ C)
    (shadow : ∀ z ∈ Y, z ∉ C → (∃ w ∈ C, G.Adj w z) →
      ∀ w ∈ C, G.Adj w z ↔ G.Adj w r)
    (p : Pair G (insert r C) x y) : Pair G Y x y := by
  rcases p with t|⟨e,l⟩
  · left
    intro z hz zx zy
    by_cases h : z ∈ C
    · exact t z (mem_insert_of_mem h) zx zy
    by_cases has : ∃ w ∈ C, G.Adj w z
    · have all := shadow z hz h has
      exact (all x hx).trans ((t r (mem_insert_self _ _) (ne_of_mem_of_not_mem hx out).symm
        (ne_of_mem_of_not_mem hy out).symm).trans (all y hy).symm)
    · exact iff_of_false (fun e => has ⟨x,hx,e⟩) (fun e => has ⟨y,hy,e⟩)
  · right
    refine ⟨e,?_⟩
    intro z hz zy xz
    by_cases h : z ∈ C
    · exact l z (mem_insert_of_mem h) zy xz
    exact l r (mem_insert_self _ _) (ne_of_mem_of_not_mem hy out).symm
      ((shadow z hz h ⟨x,hx,xz⟩ x hx).mp xz)

/-- A component off the marker's neighbourhood presents the same face
to every marker-neighbour that touches it. -/
theorem face (dh : DH G) (co : Conn G C) (out : r ∉ C)
    (far : ∀ v ∈ C, ¬G.Adj v r) (ar : G.Adj a r) (br : G.Adj b r)
    (hit : ∃ v ∈ C, G.Adj v a) (hx : x ∈ C) (xb : G.Adj x b) : G.Adj x a := by
  obtain ⟨u,hu,ua⟩ := hit
  have hi := extend (extend co hu ua) (mem_insert_self _ _) ar
  obtain ⟨w,hw,xw,rw⟩ := inside dh hi (mem_insert_of_mem (mem_insert_of_mem hx))
    (mem_insert_self _ _) (ne_of_mem_of_not_mem hx out) (far x hx) xb br.symm
  rcases mem_insert.mp hw with h|h
  · exact (rw.ne h.symm).elim
  rcases mem_insert.mp h with h|h
  · exact h ▸ xw
  · exact (far w h rw.symm).elim

/-- An external neighbour of the marker cannot distinguish two neighbours
of a far vertex unless it too is adjacent to that far vertex. -/
theorem uniform (dh : DH G) (cr : ¬G.Adj c r) (ca : G.Adj c a) (cb : G.Adj c b)
    (br : G.Adj b r) (dr : G.Adj d r) (cd : ¬G.Adj c d) (ad : G.Adj a d) :
    G.Adj b d := by
  have h := extend (extend (extend (single G c) (mem_singleton_self _) cb)
    (mem_insert_self _ _) br) (mem_insert_self _ _) dr.symm
  obtain ⟨w,hw,cw,dw⟩ := inside dh h (by simp : c ∈ _) (mem_insert_self _ _)
    (fun e => cr (e.symm ▸ dr)) cd ca ad.symm
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with h|h|h|h
  · exact (dw.ne h.symm).elim
  · exact (cr (h ▸ cw)).elim
  · exact h ▸ dw.symm
  · exact (cw.ne h.symm).elim

/-- Two intersecting attachment sets cannot have private elements on both sides. -/
theorem nested (dh : DH G) (cr : ¬G.Adj c r) (cd : ¬G.Adj c d)
    (ca : G.Adj c a) (ar : G.Adj a r) (db : G.Adj d b) (br : G.Adj b r)
    (cx : G.Adj c x) (dx : G.Adj d x) (da : ¬G.Adj d a) : G.Adj c b := by
  have h := extend (extend (extend (extend (single G c) (mem_singleton_self _) ca)
    (mem_insert_self _ _) ar) (mem_insert_self _ _) br.symm) (mem_insert_self _ _) db.symm
  obtain ⟨w,hw,cw,dw⟩ := inside dh h (by simp : c ∈ _) (mem_insert_self _ _)
    (fun e => da (e ▸ ca)) cd cx dx
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with h|h|h|h|h
  · exact (dw.ne h.symm).elim
  · exact h ▸ cw
  · exact (cr (h ▸ cw)).elim
  · exact (da (h ▸ dw)).elim
  · exact (cw.ne h.symm).elim

theorem flat (dh : DH G) (co : Conn G X) (out : r ∉ X) (sz : 1 < X.card)
    (ind : ∀ c ∈ X, ¬G.Adj c r → ∀ d ∈ X, ¬G.Adj d r → ¬G.Adj c d) :
    ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ Pair G (insert r X) x y := by
  by_cases all : ∀ x ∈ X, G.Adj x r
  · obtain ⟨x,hx,y,hy,ne,t⟩ := neighbourhood dh all sz
    refine ⟨x,hx,y,hy,ne,.inl ?_⟩
    intro z hz zx zy
    rcases mem_insert.mp hz with rfl|h
    · exact iff_of_true (all x hx) (all y hy)
    · exact t _ h zx zy
  push Not at all
  obtain ⟨a,ha,far⟩ := all
  obtain ⟨c,hc,least⟩ := exists_min_image (X.filter (fun w => ¬G.Adj w r))
    (fun w => (nbr G X w).card) ⟨a,mem_filter.mpr ⟨ha,far⟩⟩
  obtain ⟨hc,cr⟩ := mem_filter.mp hc
  have near : ∀ w ∈ nbr G X c, G.Adj w r := by
    intro w hw
    obtain ⟨hw,cw⟩ := mem_nbr.mp hw
    exact by_contra fun h => ind c hc cr w hw h cw
  by_cases small : (nbr G X c).card ≤ 1
  · obtain ⟨y,hy⟩ := co.neighbor hc sz
    obtain ⟨yx,cy⟩ := mem_nbr.mp hy
    refine ⟨c,hc,y,yx,cy.ne,.inr ⟨cy,?_⟩⟩
    intro z hz zy cz
    rcases mem_insert.mp hz with rfl|hz
    · exact cr cz
    · exact zy (card_le_one.mp small z (mem_nbr.mpr ⟨hz,cz⟩) y hy)
  have eq : ∀ x ∈ nbr G X c, ∀ y ∈ nbr G X c, ∀ z ∈ X, ¬G.Adj c z →
      G.Adj x z → G.Adj y z := by
    intro x hx y hy z hz cz xz
    by_cases zr : G.Adj z r
    · exact uniform dh cr (mem_nbr.mp hx).2 (mem_nbr.mp hy).2 (near y hy) zr cz xz
    by_contra yz
    have sub : nbr G X z ⊆ nbr G X c := by
      intro w hw
      obtain ⟨hw,zw⟩ := mem_nbr.mp hw
      have wr : G.Adj w r := by_contra fun h => ind z hz zr w hw h zw
      exact mem_nbr.mpr ⟨hw,nested dh cr cz (mem_nbr.mp hy).2 (near y hy) zw wr
        (mem_nbr.mp hx).2 xz.symm (fun h => yz h.symm)⟩
    have lt := card_lt_card (ssubset_iff_of_subset sub |>.mpr
      ⟨y,hy,fun h => yz (mem_nbr.mp h).2.symm⟩)
    exact (not_le.mpr lt) (least z (mem_filter.mpr ⟨hz,zr⟩))
  obtain ⟨x,hx,y,hy,ne,t⟩ := neighbourhood dh near (lt_of_not_ge small)
  refine ⟨x,(mem_nbr.mp hx).1,y,(mem_nbr.mp hy).1,ne,.inl ?_⟩
  intro z hz zx zy
  rcases mem_insert.mp hz with rfl|hz
  · exact iff_of_true (near x hx) (near y hy)
  by_cases cz : G.Adj c z
  · exact t z (mem_nbr.mpr ⟨hz,cz⟩) zx zy
  · exact ⟨eq x hx y hy z hz cz,eq y hy x hx z hz cz⟩

/-- Recurse only when there is a nontrivial component beyond the neighbourhood.
An internal reduction then survives all outside attachments. -/
theorem rooted (dh : DH G) {X : Finset V} {r : V} (co : Conn G X)
    (out : r ∉ X) (hit : ∃ v ∈ X, G.Adj v r) (sz : 1 < X.card) :
    ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ Pair G (insert r X) x y := by
  by_cases ind : ∀ c ∈ X, ¬G.Adj c r → ∀ d ∈ X, ¬G.Adj d r → ¬G.Adj c d
  · exact flat dh co out sz ind
  push Not at ind
  obtain ⟨c,hc,cr,d,hd,dr,cd⟩ := ind
  obtain ⟨C,sub,cc,con,cl⟩ := cluster G (show c ∈ X.filter (fun z => ¬G.Adj z r) from
    mem_filter.mpr ⟨hc,cr⟩)
  have subX : C ⊆ X := fun _ hz => (mem_filter.mp (sub hz)).1
  have far : ∀ z ∈ C, ¬G.Adj z r := fun _ hz => (mem_filter.mp (sub hz)).2
  have rC : r ∉ C := fun h => out (subX h)
  have szC := one_lt_card.mpr ⟨c,cc,d,cl c cc d (mem_filter.mpr ⟨hd,dr⟩) cd,cd.ne⟩
  have boundary : ∀ z ∈ X, z ∉ C → (∃ w ∈ C, G.Adj w z) → G.Adj z r := by
    rintro z hz nz ⟨w,hw,wz⟩
    exact by_contra fun h => nz (cl w hw z (mem_filter.mpr ⟨hz,h⟩) wz)
  have touch : ∃ a ∈ X, a ∉ C ∧ ∃ u ∈ C, G.Adj u a := by
    by_contra no
    obtain ⟨v,hv,vr⟩ := hit
    have closed : ClosedOn G X (· ∈ C) := by
      intro u _ a ha e hu
      exact by_contra fun h => no ⟨a,ha,h,u,hu,e⟩
    exact far v (co _ closed c hc cc v hv) vr
  obtain ⟨a,ha,ac,ua⟩ := touch
  have ar := boundary a ha ac ua
  obtain ⟨x,hx,y,hy,ne,p⟩ := rooted dh con ac ua szC
  refine ⟨x,subX hx,y,subX hy,ne,lift_pair hx hy ac ?_ p⟩
  intro z hz zc seen w hw
  rcases mem_insert.mp hz with rfl|hz
  · obtain ⟨v,hv,vr⟩ := seen
    exact (far v hv vr).elim
  have zr := boundary z hz zc seen
  exact ⟨face dh con rC far ar zr ua hw,face dh con rC far zr ar seen hw⟩
termination_by X.card
decreasing_by exact card_lt_card ((ssubset_iff_of_subset subX).mpr ⟨a,ha,ac⟩)

/-- Choose any edge and look in the component seen on deleting its first
endpoint. The singleton case is a pendant vertex. An edgeless graph has twins. -/
theorem prune (dh : DH G) (sz : 1 < X.card) :
    ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ Pair G X x y := by
  by_cases edge : ∃ r ∈ X, ∃ v ∈ X, G.Adj v r
  case neg =>
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp sz
    exact ⟨x,hx,y,hy,ne,.inl fun z hz _ _ =>
      iff_of_false (fun e => edge ⟨z,hz,x,hx,e⟩) (fun e => edge ⟨z,hz,y,hy,e⟩)⟩
  obtain ⟨r,hr,v,hv,vr⟩ := edge
  obtain ⟨C,sub,vc,cc,cl⟩ := cluster G (show v ∈ X.erase r from mem_erase.mpr ⟨vr.ne,hv⟩)
  have subX : C ⊆ X := Subset.trans sub (erase_subset _ _)
  have rc : r ∉ C := fun h => notMem_erase r X (sub h)
  by_cases big : 1 < C.card
  · obtain ⟨x,hx,y,hy,ne,p⟩ := rooted dh cc rc ⟨v,vc,vr⟩ big
    refine ⟨x,subX hx,y,subX hy,ne,lift_pair hx hy rc ?_ p⟩
    rintro z hz zc ⟨u,hu,uz⟩ w _
    by_cases h : z = r
    · rw [h]
    · exact (zc (cl u hu z (mem_erase.mpr ⟨h,hz⟩) uz)).elim
  · refine ⟨v,hv,r,hr,vr.ne,.inr ⟨vr,?_⟩⟩
    intro z hz zr vz
    exact vz.ne (card_le_one.mp (le_of_not_gt big) v vc z
      (cl v vc z (mem_erase.mpr ⟨zr,hz⟩) vz))
end Path103.Tree
