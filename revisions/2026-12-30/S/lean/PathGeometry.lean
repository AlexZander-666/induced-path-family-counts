import Graph

namespace Path103.Geometry
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {G : SimpleGraph V} {X Y M : Finset V} {a b c : V}

def nbr (G : SimpleGraph V) (X : Finset V) (a : V) := X.filter (G.Adj a)

@[simp] theorem mem_nbr : b ∈ nbr G X a ↔ b ∈ X ∧ G.Adj a b := mem_filter

def ClosedOn (G : SimpleGraph V) (X : Finset V) (p : V → Prop) : Prop :=
  ∀ ⦃x⦄, x ∈ X → ∀ ⦃y⦄, y ∈ X → G.Adj x y → p x → p y

def Anchored (G : SimpleGraph V) (X M : Finset V) : Prop :=
  ∀ p : V → Prop, ClosedOn G X p → (∀ x ∈ M, p x) → ∀ x ∈ X, p x

def Conn (G : SimpleGraph V) (X : Finset V) : Prop :=
  ∀ p : V → Prop, ClosedOn G X p → ∀ a ∈ X, p a → ∀ b ∈ X, p b

def Thin (G : SimpleGraph V) (X : Finset V) : Prop :=
  ∀ a ∈ X, (nbr G X a).card ≤ 2

def EndAt (G : SimpleGraph V) (X : Finset V) (a : V) : Prop :=
  a ∈ X ∧ (nbr G X a).card ≤ 1

def Line (G : SimpleGraph V) (X : Finset V) : Prop :=
  Conn G X ∧ Thin G X ∧ ∃ a, EndAt G X a

theorem only (ha : a ∈ X) (h : X.card ≤ 1) : X = {a} :=
  eq_of_subset_of_card_le (singleton_subset_iff.mpr ha) (by simpa using h) |>.symm

theorem Conn.neighbor (h : Conn G X) (ha : a ∈ X) (hX : 1 < X.card) :
    (nbr G X a).Nonempty := by
  by_contra hn
  have hs : ClosedOn G X (· = a) := by
    intro x _ y hy e he
    subst x
    exact (hn ⟨y, mem_nbr.mpr ⟨hy,e⟩⟩).elim
  have hx : X ⊆ {a} := fun x hx ↦ mem_singleton.mpr (h _ hs a ha rfl x hx)
  exact (not_le.mpr hX) (card_le_card hx |>.trans (by simp))

theorem nbr_delete (ha : a ∈ X) (h : b ∈ nbr G X a) :
    insert a (nbr G (X.erase a) b) = nbr G X b := by
  obtain ⟨_,e⟩ := mem_nbr.mp h
  have es := e.symm
  ext x
  simp only [mem_insert, mem_nbr, mem_erase]
  grind

theorem peel (hc : Conn G X) (ht : Thin G X) (ha : EndAt G X a) (hX : 1 < X.card) :
    ∃ b, nbr G X a = {b} ∧ Conn G (X.erase a) ∧ Thin G (X.erase a) ∧
      EndAt G (X.erase a) b := by
  obtain ⟨b, hb⟩ := hc.neighbor ha.1 hX
  have he := only hb ha.2
  obtain ⟨hbX, e⟩ := mem_nbr.mp hb
  have hbY := mem_erase.mpr ⟨e.ne.symm, hbX⟩
  refine ⟨b, he, ?_, ?_, hbY, ?_⟩
  · intro p hp x hx px y hy
    have ht' : ClosedOn G X (fun z ↦ if z = a then p b else p z) := by
      intro u hu v hv uv
      by_cases h₁ : u = a
      · subst u
        have hvb := mem_singleton.mp (he ▸ mem_nbr.mpr ⟨hv, uv⟩ : v ∈ ({b} : Finset V))
        subst v
        simp [e.ne.symm]
      by_cases h₂ : v = a
      · subst v
        have hub := mem_singleton.mp (he ▸ mem_nbr.mpr ⟨hu, uv.symm⟩ : u ∈ ({b} : Finset V))
        subst u
        simp [e.ne.symm]
      simpa [h₁,h₂] using hp (mem_erase.mpr ⟨h₁,hu⟩) (mem_erase.mpr ⟨h₂,hv⟩) uv
    obtain ⟨nx,xX⟩ := mem_erase.mp hx
    obtain ⟨ny,yX⟩ := mem_erase.mp hy
    simpa [ny] using hc _ ht' x xX (by simpa [nx]) y yX
  · intro x hx
    exact (card_le_card (filter_subset_filter _ (erase_subset a X))).trans
      (ht x (mem_erase.mp hx).2)
  · have hd := ht b hbX
    rw [← nbr_delete ha.1 hb, card_insert_of_notMem (by simp)] at hd
    omega

structure Trace (G : SimpleGraph V) (X : Finset V) (f : ℕ → V) : Prop where
  mem : ∀ i, i < X.card → f i ∈ X
  inj : ∀ i, i < X.card → ∀ j, j < X.card → f i = f j → i = j
  edge : ∀ i, i < X.card → ∀ j, j < X.card →
    (G.Adj (f i) (f j) ↔ (i + 1 = j ∨ j + 1 = i))

theorem trace_from {X : Finset V} {a : V} (hc : Conn G X) (ht : Thin G X) (ha : EndAt G X a) :
    ∃ f, Trace G X f ∧ f 0 = a := by
  by_cases small : X.card ≤ 1
  · refine ⟨fun _ ↦ a, ⟨fun _ _ ↦ ha.1, by intros; omega, ?_⟩, rfl⟩
    intro i hi j hj
    simp
    omega
  obtain ⟨b,he,hc',ht',hb⟩ := peel hc ht ha (by omega)
  have size := card_erase_of_mem ha.1
  obtain ⟨f,t,hf⟩ := trace_from hc' ht' hb
  let g : ℕ → V := fun n ↦ Nat.casesOn n a f
  have cross : ∀ j, j < X.card → (G.Adj (g 0) (g j) ↔ (1 = j ∨ j+1 = 0)) := by
    rintro (_|j) hj
    · simp [g]
    have hj' : j < (X.erase a).card := by omega
    have h : f j ∈ X := (mem_erase.mp (t.mem _ hj')).2
    have key : G.Adj a (f j) ↔ f j = b := by
      simpa [h] using (show f j ∈ nbr G X a ↔ f j = b by rw [he,mem_singleton])
    change G.Adj a (f j) ↔ _
    rw [key, ← hf]
    exact ⟨fun e ↦ by have := t.inj _ hj' 0 (by omega) e; omega,
      fun e ↦ congrArg f (by omega)⟩
  refine ⟨g, ⟨?_,?_,?_⟩, rfl⟩
  · rintro (_|i) hi
    · exact ha.1
    · exact (mem_erase.mp (t.mem i (by omega))).2
  · rintro (_|i) hi (_|j) hj h
    · rfl
    · exact ((mem_erase.mp (t.mem j (by omega))).1 h.symm).elim
    · exact ((mem_erase.mp (t.mem i (by omega))).1 h).elim
    · exact congrArg Nat.succ (t.inj i (by omega) j (by omega) h)
  · rintro (_|i) hi j hj
    · exact cross _ hj
    cases j with
    | zero => rw [SimpleGraph.adj_comm, cross _ hi, or_comm]
    | succ j =>
      change G.Adj (f i) (f j) ↔ _
      rw [t.edge i (by omega) j (by omega)]
      omega
termination_by X.card
decreasing_by omega

variable {f : ℕ → V}

def Trace.equiv (t : Trace G X f) : Fin X.card ≃ X :=
  let g := fun i : Fin X.card ↦ (⟨f i, t.mem _ i.isLt⟩ : X)
  Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨fun i j h ↦ Fin.ext (t.inj _ i.isLt _ j.isLt (congrArg Subtype.val h)), by simp⟩)

theorem Trace.hit (t : Trace G X f) (ha : a ∈ X) : ∃ i, i < X.card ∧ f i = a := by
  obtain ⟨i,hi⟩ := t.equiv.surjective ⟨a,ha⟩
  exact ⟨i,i.isLt,congrArg Subtype.val hi⟩

theorem Trace.conn (t : Trace G X f) : Conn G X := by
  intro p hp x hx px y hy
  obtain ⟨i,hi,rfl⟩ := t.hit hx
  obtain ⟨j,hj,rfl⟩ := t.hit hy
  have all : ∀ k, k < X.card → (p (f k) ↔ p (f 0)) := by
    intro k
    induction k with
    | zero => exact fun _ ↦ Iff.rfl
    | succ k ih =>
      intro hk
      have hk' : k < X.card := by omega
      have e := (t.edge k hk' _ hk).mpr (.inl rfl)
      exact Iff.trans ⟨hp (t.mem _ hk) (t.mem _ hk') e.symm,
        hp (t.mem _ hk') (t.mem _ hk) e⟩ (ih hk')
  exact (all j hj).mpr ((all i hi).mp px)

theorem Trace.thin (t : Trace G X f) : Thin G X := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := t.hit hx
  refine le_trans (card_le_card (t := {f (i-1), f (i+1)}) ?_) card_le_two
  intro y hy
  obtain ⟨hy,e⟩ := mem_nbr.mp hy
  obtain ⟨j,hj,rfl⟩ := t.hit hy
  simp only [mem_insert,mem_singleton]
  rcases (t.edge i hi j hj).mp e with h | h
  · exact Or.inr (congrArg f (by omega))
  · exact Or.inl (congrArg f (by omega))

theorem Trace.ends (t : Trace G X f) (i : ℕ) (hi : i < X.card) :
    EndAt G X (f i) ↔ (i = 0 ∨ i+1 = X.card) := by
  constructor
  · intro h
    by_contra hn
    have e : f (i-1) = f (i+1) := card_le_one.mp h.2 _
      (mem_nbr.mpr ⟨t.mem _ (by omega), (t.edge _ hi _ (by omega)).mpr (by omega)⟩) _
      (mem_nbr.mpr ⟨t.mem _ (by omega), (t.edge _ hi _ (by omega)).mpr (by omega)⟩)
    have := t.inj _ (by omega) _ (by omega) e
    omega
  · intro h
    refine ⟨t.mem _ hi, card_le_one.mpr ?_⟩
    intro x hx y hy
    obtain ⟨hx,ex⟩ := mem_nbr.mp hx
    obtain ⟨hy,ey⟩ := mem_nbr.mp hy
    obtain ⟨j,hj,rfl⟩ := t.hit hx
    obtain ⟨k,hk,rfl⟩ := t.hit hy
    have := (t.edge _ hi _ hj).mp ex
    have := (t.edge _ hi _ hk).mp ey
    exact congrArg f (by omega)

theorem line_iff : Line G X ↔ IsInducedPathSet G X := by
  constructor
  · rintro ⟨hc,ht,a,ha⟩
    obtain ⟨f,t,_⟩ := trace_from hc ht ha
    exact ⟨⟨a,ha.1⟩,t.equiv,fun i j ↦ t.edge _ i.isLt _ j.isLt⟩
  · rintro ⟨⟨a,ha⟩,e,h⟩
    let f := fun i ↦ if hi : i < X.card then (e ⟨i,hi⟩).val else a
    have t : Trace G X f := by
      constructor
      · intro i hi; simp [f,hi]
      · intro i hi j hj he
        exact congrArg Fin.val (e.injective (Subtype.ext
          (show (e ⟨i,hi⟩).val = (e ⟨j,hj⟩).val by simpa [f,hi,hj] using he)))
      · intro i hi j hj; simpa [f,hi,hj] using h ⟨i,hi⟩ ⟨j,hj⟩
    exact ⟨t.conn,t.thin,f 0,(t.ends 0 (card_pos.mpr ⟨a,ha⟩)).mpr (.inl rfl)⟩

#print axioms line_iff
