import Metric103
namespace Path103.Tree
open Geometry Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {X Y : Finset V} {a b c r : V}

theorem single (G : SimpleGraph V) (a : V) : Conn G {a} := by
  intro p _ x hx px y hy
  rwa [mem_singleton.mp hy,← mem_singleton.mp hx]

theorem extend (h : Conn G X) (ha : a ∈ X) (e : G.Adj a b) :
    Conn G (insert b X) := by
  intro p hp x hx px y hy
  have sub : X ⊆ insert b X := subset_insert _ _
  have cp : ClosedOn G X p := fun _ hu _ hv => hp (sub hu) (sub hv)
  have pa : p a := by
    rcases mem_insert.mp hx with rfl|hx
    · exact hp (mem_insert_self _ _) (sub ha) e.symm px
    · exact h p cp x hx px a ha
  rcases mem_insert.mp hy with rfl|hy
  · exact hp (sub ha) (mem_insert_self _ _) e pa
  · exact h p cp a ha pa y hy

theorem cluster (G : SimpleGraph V) (ha : a ∈ X) :
    ∃ C ⊆ X, a ∈ C ∧ Conn G C ∧ ∀ x ∈ C, ∀ y ∈ X, G.Adj x y → y ∈ C := by
  let D := X.powerset.filter (fun C => a ∈ C ∧ Conn G C)
  have spec : ∀ C, C ∈ D ↔ C ⊆ X ∧ a ∈ C ∧ Conn G C :=
    fun C => by simp [D]
  obtain ⟨C,hC,m⟩ := exists_max_image D card
    ⟨{a}, (spec _).mpr ⟨singleton_subset_iff.mpr ha,mem_singleton_self _,single G a⟩⟩
  obtain ⟨sub,ac,cc⟩ := (spec C).mp hC
  refine ⟨C,sub,ac,cc,?_⟩
  intro x hx y hy e
  by_contra no
  have le := m (insert y C) ((spec _).mpr ⟨insert_subset hy sub,mem_insert_of_mem ac,
    extend cc hx e⟩)
  rw [card_insert_of_notMem no] at le
  omega

def Twins (G : SimpleGraph V) (X : Finset V) (x y : V) : Prop :=
  ∀ z ∈ X, z ≠ x → z ≠ y → (G.Adj x z ↔ G.Adj y z)

/-- If adjoining a vertex connects a disconnected subset of a neighbourhood,
it must see that entire subset. Opposite shores have a two-edge shortcut. -/
theorem universal (dh : DH G) (hr : ∀ x ∈ X, G.Adj x r) (bad : ¬Conn G X)
    (good : Conn G (insert a X)) : ∀ x ∈ X, G.Adj x a := by
  unfold Conn at bad
  push Not at bad
  obtain ⟨p,hp,u,hu,pu,v,hv,pv⟩ := bad
  intro x hx
  have other : ∃ y ∈ X, ¬(p x ↔ p y) := by
    by_cases px : p x
    · exact ⟨v,hv,fun e => pv (e.mp px)⟩
    · exact ⟨u,hu,fun e => px (e.mpr pu)⟩
  obtain ⟨y,hy, diff⟩ := other
  have iff : ∀ i ∈ X, ∀ j ∈ X, G.Adj i j → (p i ↔ p j) :=
    fun _ hi _ hj e => ⟨hp hi hj e,hp hj hi e.symm⟩
  obtain ⟨w,hw,xw,yw⟩ := inside dh good (mem_insert_of_mem hx) (mem_insert_of_mem hy)
    (fun e => diff (by rw [e])) (fun e => diff (iff x hx y hy e)) (hr x hx) (hr y hy)
  rcases mem_insert.mp hw with rfl|hw
  · exact xw
  · exact (diff ((iff x hx w hw xw).trans (iff y hy w hw yw).symm)).elim

/-- Twins in any nontrivial subset of a neighbourhood, by shrinking to a
component or a maximal disconnected subset. -/
theorem neighbourhood {X : Finset V} (dh : DH G) (hr : ∀ x ∈ X, G.Adj x r) (size : 1 < X.card) :
    ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ Twins G X x y := by
  by_cases full : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → G.Adj x y
  · obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp size
    exact ⟨x,hx,y,hy,ne,fun z hz zx zy =>
      iff_of_true (full x hx z hz zx.symm) (full y hy z hz zy.symm)⟩
  by_cases edges : ∃ x ∈ X, ∃ y ∈ X, G.Adj x y
  case neg =>
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp size
    exact ⟨x,hx,y,hy,ne, fun z hz _ _ => iff_of_false (fun e => edges ⟨x,hx,z,hz,e⟩)
      (fun e => edges ⟨y,hy,z,hz,e⟩)⟩
  have smaller : ∃ Y : Finset V, Y ⊂ X ∧ 1 < Y.card ∧
      ∀ x ∈ Y, ∀ y ∈ Y, ∀ z ∈ X, z ∉ Y → (G.Adj x z ↔ G.Adj y z) := by
    by_cases hc : Conn G X
    · push Not at full
      obtain ⟨a,ha,b,hb,ne,no⟩ := full
      have bad : ¬Conn G {a,b} := by
        intro h
        have cp : ClosedOn G {a,b} (· = a) := by
          intro i _ j hj e eq
          subst i
          rcases mem_insert.mp hj with h|h
          · exact h
          · exact (no ((mem_singleton.mp h) ▸ e)).elim
        exact ne (h _ cp a (by simp) rfl b (by simp)).symm
      let D := X.powerset.filter (fun C => ¬Conn G C)
      have spec : ∀ C, C ∈ D ↔ C ⊆ X ∧ ¬Conn G C := fun C => by simp [D]
      have ab : ({a,b} : Finset V) ∈ D := (spec _).mpr ⟨insert_subset ha (singleton_subset_iff.mpr hb),bad⟩
      obtain ⟨C,hC,m⟩ := exists_max_image D card ⟨_,ab⟩
      obtain ⟨sub,nc⟩ := (spec _).mp hC
      refine ⟨C,⟨sub,fun rev => nc ((Subset.antisymm rev sub) ▸ hc)⟩,
        lt_of_lt_of_le (one_lt_card.mpr ⟨a,by simp,b,by simp,ne⟩) (m _ ab),?_⟩
      intro x hx y hy z hz out
      have co : Conn G (insert z C) := by
        by_contra h
        have le := m _ ((spec _).mpr ⟨insert_subset hz sub,h⟩)
        rw [card_insert_of_notMem out] at le
        omega
      have all := universal dh (fun w hw => hr w (sub hw)) nc co
      exact iff_of_true (all x hx) (all y hy)
    · obtain ⟨x,hx,y,hy,e⟩ := edges
      obtain ⟨C,sub,xc,cc,cl⟩ := cluster G hx
      exact ⟨C,⟨sub,fun rev => hc ((Subset.antisymm sub rev) ▸ cc)⟩,
        one_lt_card.mpr ⟨x,xc,y,cl x xc y hy e,e.ne⟩,
        fun u hu v hv z hz out => iff_of_false
          (fun f => out (cl u hu z hz f)) (fun f => out (cl v hv z hz f))⟩
  obtain ⟨Y,sub,sz,eq⟩ := smaller
  obtain ⟨x,hx,y,hy,ne,t⟩ := neighbourhood (X := Y) dh (fun z hz => hr z (sub.1 hz)) sz
  refine ⟨x,sub.1 hx,y,sub.1 hy,ne,?_⟩
  intro z hz zx zy
  by_cases h : z ∈ Y
  · exact t z h zx zy
  · exact eq x hx y hy z hz h
termination_by X.card
decreasing_by exact card_lt_card sub
end Path103.Tree
