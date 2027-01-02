import NR15.Flag.BeamPale
/-! The row surfaces used by the segmented physical pass have
exactly the original black and white support. -/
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


open NR53.Phys.Bands NR15.Tier
variable {M : Fold.Panel F} {m : ℕ} {Y : Publication F N L}
  {x : Cabinet F} {g : ℕ} {j : Fin N} [DecidableEq F]



open Shadow
variable {Q₀ : Set (Fin N)} {W : Fin N → Fin N → F}
    {Z : Fin N → F} {t : ℕ}
    {a : Fold.Slot x} {b₀ : Level.Sound N x}
    {V : Type} [AddCommGroup V] [Module F V]
    {B : Wedge.Form F V} {E : ℕ → (Fin N → F) →ₗ[F] V}
    (o : Level.Own x N) (sum : ∀ i : Fin N, Pile.Sums i.val (x.2 i.val))
    (walk : Pale.Walk x A τ f pay s Y B E)

namespace Flood
open NR15.Flag.Aux TF
variable [Fintype U] [Fintype L]
    {d : ChildrenAt z k → Ledger F N L}
    (r : Scene x A τ f pay Y g T z q k d)
    (ws : ∀ b : ChildrenAt z k, Physical x s (g+1) (z.hubs.hub b.val) W)
    {X : ∀ b, Fin (d b).n → Fin N → F}
    (arms : ∀ b : ChildrenAt z k, Under x (g+1) (z.hubs.hub b.val) s (d b) (X b))

local notation "pin₀" => (R.hub k)
local notation "step₀" => (Drain.before R p h)
local notation "left₀" => (step₀ pin₀)
local notation "right₀" => (p pin₀ + ((Prod.fst (h pin₀) : ℕ) : ℤ))


open Beam
variable {E₀ : Pullback F N} {uid : Fin N → ℕ} {e : Sluice.Entry F}
    {t₀ : ℤ}

variable {a₀ : Alt A} (h₀ : Tide x A τ f pay s Y a₀ E₀ 0)
    (v₀ : Level.Sound N x)
include h₀ v₀

theorem surface_color (b : Physical x s g i W) :
    Colored s (surface x E₀ g i W t₀) :=
  fun j m => h₀.solid_at v₀ g (b j m).shade

theorem surface_zone (b : Physical x s g i W) (m : j ∈ Level.cell x g i) :
    (surface x E₀ g i W t₀).atRow j ∈ zone F (Level.cell x g i) :=
  h₀.zone_at v₀ le_rfl (zone_iff.mpr (b j m).inside)

include r ws in
theorem before_color :
    Colored s (beforeAt x E₀ g pin₀ W t₀) := by
  intro i h
  have m := (r.calendar.slice.agrees r.positive.le).mp h
  exact h₀.solid_at v₀ (g+1) (sample r ws m).color

theorem expand_color (b : Physical x s (Fold.bot a) (Fold.hub v₀ a) W) :
    Colored s (expandAt v₀ a E₀ W t₀) :=
  fun i m => h₀.solid_at v₀ _ (basis b (Fold.in_body.mpr m)).shade

theorem under_color {d₀ : Ledger F N L} {X : Fin d₀.n → Fin N → F}
    (b : Under x g i s d₀ X) (j : Fin d₀.n) :
    solid s (d₀.tint j) (E₀ g (X j)) := h₀.solid_at v₀ g (b.tint j)

theorem under_zone {d₀ : Ledger F N L} {X : Fin d₀.n → Fin N → F}
    (b : Under x g i s d₀ X) (j : Fin d₀.n) :
    E₀ g (X j) ∈ zone F (Level.cell x g i) :=
  h₀.zone_at v₀ le_rfl (zone_iff.mpr (b.loc j))

end Flood
end NR15.Flag.Ordered

