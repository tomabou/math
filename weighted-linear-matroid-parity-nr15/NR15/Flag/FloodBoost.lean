import NR15.Flag.FloodStream
/-! The compressed shear gives a full set of admissible
physical copies at the next layer. -/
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
variable {M : Fold.Panel F} {Y : Publication F N L}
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
open Pale

local notation "top₀" => (Fold.top a)
local notation "bot₀" => (Fold.bot a)
local notation "hub₀" => (Fold.hub b₀ a)
local notation "base₀" => (Level.cell x bot₀ hub₀)
local notation "all₀" => (Level.cell x top₀ hub₀)
local notation "ink₀" => (W hub₀)
variable (ws : Physical x s (Fold.bot a) (Fold.hub b₀ a) W)
    (m : i ∈ Fold.Body b₀ a)

local notation "gate₀" => (entry b₀ a i)
local notation "head₀" => (startAt b₀ a W i)
local notation "tip₀" => (bonus b₀ a W i)
local notation "bus₀" => (boost b₀ a W i)
local notation "pre₀" => (wageOn N x gate₀ i)

theorem stays : base₀ ⊆ all₀ :=
  fun _ h => Fold.persists (Fold.in_core.mpr h) le_rfl (Fold.depth b₀ a)

theorem drift_loc {C : Set (Fin N)} {a d : ℕ} {b : ℤ}
    {U₀ V₁ : Fin N → F} (h : i ∈ C)
    (l : ∀ j, U₀ j ≠ 0 → j ∈ C) (r : ∀ j, V₁ j ≠ 0 → j ∈ C) :
    ∀ j, drift x a d i V₁ b U₀ j ≠ 0 → j ∈ C := by
  intro j e
  by_contra f
  have y : j ≠ i := fun q => f (q.symm ▸ h)
  have u := not_ne_iff.mp (mt (l j) f)
  have v := not_ne_iff.mp (mt (r j) f)
  exact e (by simp [drift,carry,axis,u,v,y])

include ws o sum walk

theorem put : Physical x s top₀ hub₀ (boost b₀ a W) := by
  intro i t
  have d := main ws
  have l := d.sub stays
  by_cases e : i = hub₀
  · subst i
    rw [boost,ite_eq_left rfl]
    exact ⟨l.inside,l.shade,pin_cost o sum walk ws le_rfl (Fold.depth b₀ a)⟩
  have u := Fold.in_body.mpr t
  have z := basis ws u
  have v := law o sum walk ws u
  have w := stay b₀ a u
  have m : entry b₀ a i ≤ bot₀ := min_le_left ..
  have p := pin_cost o sum walk ws w m
  have q := part o sum walk ws w m
  rw [boost,ite_eq_right e]
  refine ⟨drift_loc (Fold.in_body.mp (Fold.home _ _)) z.inside l.inside,
    drift_color v z.grade z.shade q p d.shade,?_⟩
  have h := drift_price v z.grade (by simp [axis,Ne.symm e]) z.shade q p
  have r := (v i (fun h => by
    have k := z.grade.exact i
    simp [h,axis] at k)).rate e
  rw [r,add_sub_cancel_right] at h
  exact h

end Flood
end NR15.Flag.Ordered

