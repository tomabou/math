import NR15.Flag.OrderedTransferLedger

/-! A physical retirement support has at most one nonzero value.
Consequently the prior-status bit and the local mark price may be
passed between neighboring panels as scalars. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}



open Pf.Tag.Setting
variable {B : Finset L} {own : H → Set L}
    (shape : Shape R p s P)
    (det : Determined Q T) (eq : (fun i => forget (Q i)) = P)
    (m : k ∈ T) (book : Account Q T pay own)

include shape det eq m book in
theorem unique_leg : Subsingleton (Leg Q R.hub k B) := by
  constructor
  rintro ⟨v,t,_⟩ ⟨y,u,_⟩
  suffices v = y by subst y; rfl
  obtain ⟨a,b,x,r⟩ := t
  obtain ⟨a',b',x',w⟩ := u
  have xeq := det.one m r w
  have z := (book.price _ m r).2.trans (book.price _ m w).2.symm
  subst x' a'
  have key := ((shape.real _).bound (Real eq r)).1.forget_side.focus_unique
    ((shape.real _).bound (Real eq w)).1.forget_side (R.hub k)
  rwa [focused shape (Real eq r),focused shape (Real eq w)] at key

theorem Calendar.unique [Fintype U] (a : Calendar A τ f pay s R p h P T Q)
    (m : k ∈ T) : Subsingleton (Leg Q R.hub k B) :=
  unique_leg (a.data.saved.shape a.data.odd) a.labels.2 a.labels.1.forgetful m a.labels.1.account

end NR15.Flag.Ordered
