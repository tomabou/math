import NR15.Flag.IvoryPick

/-! A pale layer's old choices specify admissible choices at
the new physical names, including both relative orders. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree NR15.Flag.Ordered
open NR15.Root NR53.Phys.Bands
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i j : Fin N}
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
  {Y : Publication F N L}
  {x : Cabinet F} {g : ℕ} {a : Node N}

variable {M : ℕ} {σ : Fin N → Fin M}
  {p' s' : Fin M → ℤ} {h' : Fin M → Pile F}
  {U' H' : Type} {D' : Skew.Family F (Fin M) U'} {R' : Hubs D' H'}
  {P' : H' → FamilyOut F (Fin M)}
  {L' : Type} [DecidableEq L']
  {z' : Layer R' p' s' h' P'} {q' : z'.Tops → Tagged F (Fin M) L'}
  {k' : H'} {T' : Set H'} {i' j' : Fin M}
  {K' : Type} {τ' : Reprice.Task K' M}
  {A' : Matrix (Fin M) (Fin M) F} {f' : L' → K'} {pay' : L' → ℤ}
  {Y' : Publication F M L'}
  {y : Cabinet F} {g' : ℕ} {b : Node M}

open NR15.Flag.Ordered.TF
variable [Fintype L] [Fintype L'] [DecidableEq F]
    {d : ↥(NR15.Flag.Ordered.TF.Children z k) → Ledger F N L}
    {d' : ↥(NR15.Flag.Ordered.TF.Children z' k') → Ledger F M L'}
    {e : Cells d ≃ Cells d'}



namespace Ivory
open NR15.Flag.Ordered.Pale
variable [Fintype U] [Fintype U'] {I : ChildrenAt z k ≃ ChildrenAt z' k'} {u : ChildrenAt z k}
  (same : ∀ i, Cloned σ (d i) (d' (I i)))

variable {same} (m₀ : Mirror d d' u same)
include m₀

omit m₀ in
theorem post_cross (q : Option (Pair d u)) :
    Pale.post (I u) (q.map (change same)) = I (Pale.post u q) := by
  cases q <;> rfl

def refit {n : ℕ} {π : ChildrenAt z k → ℕ}
    (m₀ : Mirror d d' u same) (tiny : ∀ i : ChildrenAt z k, i ≠ u → (d i).n = 1)
    (h₀ : Agenda d u π n) :
    Agenda d' (I u) (π ∘ I.symm) n where
  group i := (h₀.group i).map (change same)
  old i := translate (same u) (h₀.old i)
  main i := h₀.main ((finCongr (same u).width).symm i)
  left r := h₀.left ((cross same tiny).symm r)
  right r := h₀.right ((cross same tiny).symm r)
  byGroup i j e := h₀.byGroup i j (by
    rw [post_cross,post_cross,Function.comp_apply,Function.comp_apply,
      I.symm_apply_apply,I.symm_apply_apply] at e
    exact e)
  byMain := fun _ _ e => h₀.byMain (show (finCongr (same u).width).symm _ <
    (finCongr (same u).width).symm _ from e)
  precedes r := h₀.precedes _
  central i := by rw [h₀.central]; rfl
  retain i := by rw [h₀.retain]; rfl
  early r := by
    rw [h₀.early,Option.map_some]
    exact congrArg some ((cross same tiny).apply_symm_apply r)
  late r := by
    rw [h₀.late,Option.map_some]
    exact congrArg some ((cross same tiny).apply_symm_apply r)
  all j := by
    rcases h₀.all j with ⟨i,rfl⟩|⟨r,w⟩
    · exact Or.inl ⟨finCongr (same u).width i,rfl⟩
    exact Or.inr ⟨cross same tiny r,by rw [Equiv.symm_apply_apply];exact w⟩
  chosen r := by
    obtain ⟨r,rfl⟩ := (cross same tiny).surjective r
    rw [Equiv.symm_apply_apply]
    exact m₀.picked (h₀.chosen r)

end Ivory
end NR15.Flag.Aux
