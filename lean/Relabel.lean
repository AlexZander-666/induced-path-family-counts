import Formula
import TableVertices

/-! The plan uses sums of unit types. Transport its labelled words to arbitrary
original vertex labels without counting a traversal or permuting a path twice. -/
namespace Path103
open Finset Equiv
open scoped Classical
noncomputable section
variable {V Z : Type} [Fintype V] [DecidableEq V] [Fintype Z] [DecidableEq Z]
  {a b : ℕ} (G : SimpleGraph V) (e : Z ≃ V)

omit [DecidableEq V] [DecidableEq Z] in
theorem relabel_size (P : V → Prop) [DecidablePred P] :
    (univ.filter P).card = (univ.filter (fun z ↦ P (e z))).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (e.subtypeEquiv fun _ ↦ Iff.rfl).symm

def pull (f : Slots a b → PathSet G) : Tables.Slots a b (Finset Z) :=
  (fun i ↦ e.finsetCongr.symm (f (.inl i)).val,
   fun j ↦ e.finsetCongr.symm (f (.inr j)).val)

omit [Fintype V] [DecidableEq V] [Fintype Z] [DecidableEq Z] in
theorem pull_apply (f : Slots a b → PathSet G) (i : Slots a b) :
    Sum.elim (pull G e f).1 (pull G e f).2 i = e.finsetCongr.symm (f i).val := by
  cases i <;> rfl

theorem pull_score (f : Slots a b → PathSet G) :
    blockProfile Subtype.val slotWeight f = Tables.score (pull G e f) := by
  unfold Tables.score blockProfile profile
  rw [relabel_size e, relabel_size e (fun v ↦ _ = (1 : ℕ))]
  simp only [id_eq, pull_apply, finsetCongr_symm, finsetCongr_apply, mem_map_equiv,
    symm_symm]
  rfl

omit [Fintype V] [DecidableEq V] [Fintype Z] [DecidableEq Z] in
theorem pull_inj : Function.Injective (pull (a := a) (b := b) G e) := by
  intro f g he
  funext i
  apply Subtype.ext
  apply e.finsetCongr.symm.injective
  rw [← pull_apply, ← pull_apply, he]

theorem root_bridge (ok : Finset Z → Bool)
    (correct : ∀ X, ok X = true ↔ IsInducedPathSet G (X.map e.toEmbedding))
    (a b u s : ℕ) :
    forcedCount (fun p : PathSet G ↦ p.val) a b u s =
      Tables.rootCount a b ok (u,s) := by
  refine card_bij (fun f _ ↦ pull G e f) ?_ (fun _ _ _ _ h ↦ pull_inj G e h) ?_
  · intro f hf
    have hv (p : PathSet G) : ok (e.finsetCongr.symm p.val) = true := by
      rw [correct, ← finsetCongr_apply, apply_symm_apply]
      exact p.property
    exact mem_filter.mpr ⟨mem_univ _, fun i ↦ hv (f (.inl i)), fun j ↦ hv (f (.inr j)),
      (pull_score G e f).symm.trans (mem_filter.mp hf).2⟩
  · intro x hx
    obtain ⟨hl,hr,hs⟩ := (mem_filter.mp hx).2
    let f : Slots a b → PathSet G := Sum.elim
      (fun i ↦ ⟨e.finsetCongr (x.1 i), (correct _).mp (hl i)⟩)
      (fun j ↦ ⟨e.finsetCongr (x.2 j), (correct _).mp (hr j)⟩)
    have he : pull G e f = x := by
      apply Prod.ext <;> funext i <;> simp only [pull, f, Sum.elim_inl, Sum.elim_inr, symm_apply_apply]
    refine ⟨f, mem_filter.mpr ⟨mem_univ _, ?_⟩, he⟩
    rw [pull_score G e, he]
    exact hs

variable {Q : Type} [Fintype Q] [DecidableEq Q]

def evalTable (T : Tables.Plan Q Z) (ok : Q → Bool) (a b u s : ℕ) : ℕ :=
  Tables.acceptTable ok (T.table a b) (u,s)

theorem plan_cell (T : Tables.Plan Q Z) (ok : Q → Bool)
    (correct : ∀ X, ok (T.run X) = true ↔ IsInducedPathSet G (X.map e.toEmbedding))
    (k u s : ℕ) :
    (numerator k u s (evalTable T ok) / (k.factorial : ℤ)).toNat = unorderedCount G k u s := by
  have he : evalTable T ok = forcedCount (fun p : PathSet G ↦ p.val) := by
    funext a b u s
    rw [root_bridge G e (ok ∘ T.run) correct, evalTable, Tables.Plan.root_correct]
  rw [he, extract_cell]

end
end Path103
#print axioms Path103.plan_cell
