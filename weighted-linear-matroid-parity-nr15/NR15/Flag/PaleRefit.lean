import NR15.Flag.IvoryComplete
import NR15.Flag.IvoryGood

/-! Reuse of a full white layer, preserving the addresses of outputs. -/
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



variable [Fintype U] [Fintype U']

variable (r : Scene x A τ f pay Y g T z q k d)
    (r' : Scene y A' τ' f' pay' Y' g' T' z' q' k' d')

    {I : ChildrenAt z k ≃ ChildrenAt z' k'}
    {u : ChildrenAt z k}
    (a₀ : Relation z k z' k' σ I)


namespace Ivory
open NR15.Flag.Ordered.Pale

variable {π : ChildrenAt z k → ℕ} {n : ℕ}
    (l : Sane d u π n)
    (same : ∀ i, Cloned σ (d i) (d' (I i)))
    {tag : L → ℕ} {tag' : L' → ℕ}
    (labels : ∀ i, Agreed tag tag' (d i) (d' (I i)))

include r r' a₀ l same labels in
theorem completed_in_order (w : Agenda d u π n)
    (main : ∀ j, (w.main j).val = n - (d u).n + j.val) :
    ∃ w' : Agenda d' (I u) (π ∘ I.symm) n, Sane d' (I u) (π ∘ I.symm) n ∧
      AtCell y Y' s' g' (R'.hub k') w'.result ∧
      Cloned σ w.result w'.result ∧ Agreed tag tag' w.result w'.result ∧
      ∀ j, (w'.main j).val = n - (d' (I u)).n + j.val := by
  have m := a₀.mirror (same:=same) r r' l.main
  have l' := l.transport a₀ same
  let w' := refit m l.tiny w
  refine ⟨w',l',l'.post r' w',?_,marked m l.tiny w labels,?_⟩
  · exact cloned m l.tiny
      (stable r.calendar r.here r.good l.main l.plain w)
      (stable r'.calendar r'.here r'.good l'.main l'.plain w')

  intro j
  have e := main ((finCongr (same u).width).symm j)
  have p : n - (d' (I u)).n = n - (d u).n := congrArg (n - ·) (same u).width.symm
  rw [p]
  exact e

end Ivory
end NR15.Flag.Aux


