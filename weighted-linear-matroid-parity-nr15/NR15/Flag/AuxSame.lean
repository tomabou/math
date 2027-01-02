import NR15.Flag.AuxPaired
import NR15.Flag.AuxRank
import NR15.Root.Reorder

/-! The complete ordered dictionary on a retained node has
unchanged equality data after reindexing. -/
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


structure Congruent (d : ↥(NR15.Flag.Ordered.TF.Children z k) → Ledger F N L)
    (d' : ↥(NR15.Flag.Ordered.TF.Children z' k') → Ledger F M L')
    (e : Cells d ≃ Cells d') (σ : Fin N → Fin M) : Prop where
  post : NR15.Root.Flag.M1.Align e (post d') (post d)
  places : ∀ i, coords d' (e i) = send F σ (coords d i)

namespace Congruent
variable (r : Congruent d d' e σ) (l : Paired z k z' k' σ)
    (sides : ∀ i, coords d i ∈ zone F (grove R k))
include r l sides

theorem initial :
    NR15.Flag.Ordered.TF.start d' ∘ e = NR15.Flag.Ordered.TF.start d := by
  funext i
  rw [NR15.Flag.Ordered.TF.start,NR15.Flag.Ordered.TF.start,
    Function.comp_apply,Function.comp_apply,r.places,l.trial _ (sides i)]
  rfl

theorem matrix (a : Work d) (b : Work d') :
    (input d').submatrix e e = input d := by
  apply fixed_form (g := Paired.shift z k z' k' σ ∘ coords d) (a:=a.stars) (u:=a.full)
  · intro i j
    change (contact z').val (coords d' (e i)) (coords d' (e j)) = _
    rw [r.places,r.places,l.correction (sides i) (sides j)]
    rfl
  exact fun _ t => NR15.Root.Flag.flat_choice (r.post.stars b.stars) t.2.1 t.2.2

end Congruent
end NR15.Flag.Aux
