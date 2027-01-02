import NR15.Flag.AuxRename

/-! A pair of presentations of the same node. No equality of
the underlying input-pair types is needed. -/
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


structure Paired (z : Layer R p s h P) (k : H) (z' : Layer R' p' s' h' P')
    (k' : H') (σ : Fin N → Fin M) : Prop where
  pin : R'.hub k' = σ (R.hub k)
  trial : ∀ w ∈ zone F (grove R k), NR15.Tier.Tree.trial z' k' (send F σ w) = NR15.Tier.Tree.trial z k w
  form : ∀ w ∈ zone F (grove R k), ∀ v ∈ zone F (grove R k),
    (restrictedForm z' k').val (send F σ w) (send F σ v) = (restrictedForm z k).val w v

theorem paired (m : Boundary x a z k) (n : Boundary y b z' k')
    (c : Corresponds x y σ a b) (t : b.1 = σ a.1) : Paired z k z' k' σ := by
  have e (i : Fin N) : i ∈ grove R k → i ∈ region x a := (m.space _).mpr
  refine ⟨by rw [← m.pin,← n.pin,t],?_,?_⟩
  · intro w u
    apply localized (A := (trial z' k').comp (send F σ)) u
    intro i l
    rw [LinearMap.comp_apply,send_axis,← n.exact_read (c.enter (e _ l)),
      c.sample_at t m.site (e _ l),m.exact_read (e _ l)]
  intro w u v r
  apply localized₂ (A := (restrictedForm z' k').pull (send F σ)) u r
  intro i l j h
  change (restrictedForm z' k').val (send F σ (axis F i)) (send F σ (axis F j)) = _
  rw [send_axis,send_axis,n.exact_pair (c.enter (e _ l)) (c.enter (e _ h)),
    m.exact_pair (e _ l) (e _ h),c.internal_at (e _ l) (e _ h)]

namespace Paired
variable (l : Paired z k z' k' σ)
include l

def shift (z : Layer R p s h P) (k : H) (z' : Layer R' p' s' h' P')
    (k' : H') (σ : Fin N → Fin M) (v : Fin N → F) :=
  (contact z').val (axis F (R'.hub k')) (send F σ v) -
    (contact z).val (axis F (R.hub k)) v

theorem correction {w v : Fin N → F} (u : w ∈ zone F (grove R k))
    (r : v ∈ zone F (grove R k)) :
    (contact z').val (send F σ w) (send F σ v) =
      (contact z).val w v + NR15.Tier.Tree.trial z k w * Paired.shift z k z' k' σ v -
        Paired.shift z k z' k' σ w * NR15.Tier.Tree.trial z k v := by
  have g := l.form _ u _ r
  rw [restrictedForm,restrictedForm,restricted_at,restricted_at,l.trial _ u,l.trial _ r,
    (contact z').skew (send F σ w) (axis F (R'.hub k')),
    (contact z).skew w (axis F (R.hub k))] at g
  unfold shift
  linear_combination g

end Paired
end NR15.Flag.Aux
