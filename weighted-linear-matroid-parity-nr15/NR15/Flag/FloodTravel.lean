import NR15.Flag.FloodHeavy
/-! Every side axis enters at the boundary with its own tiny
pair. The old center has the same physical value at each entrance. -/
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
open Pale

local notation "top₀" => (Fold.top a)
local notation "bot₀" => (Fold.bot a)
local notation "hub₀" => (Fold.hub b₀ a)
local notation "base₀" => (Level.cell x bot₀ hub₀)
local notation "all₀" => (Level.cell x top₀ hub₀)
local notation "ink₀" => (W hub₀)
variable (ws : Physical x s (Fold.bot a) (Fold.hub b₀ a) W)
    (m : i ∈ Fold.Body b₀ a)


def entry (b : Level.Sound N x) (a : Fold.Slot x) (i : Fin N) :=
  min (Fold.bot a) (Fold.gate b a i)

theorem entry_core (u : i ∈ Fold.Core b₀ a) : entry b₀ a i = bot₀ :=
  min_eq_left ((Fold.gate_iff (Fold.depth b₀ a) le_rfl).mp (Fold.in_core.mp u)).le
theorem entry_side (u : i ∈ Fold.Body b₀ a \ Fold.Core b₀ a) :
    entry b₀ a i = Fold.gate b₀ a i := min_eq_right (Fold.limits u).2

theorem stay (b : Level.Sound N x) (d : Fold.Slot x)
    (u : i ∈ Fold.Body b d) : Fold.top d ≤ entry b d i :=
  le_min (Fold.depth b d)
    ((Fold.gate_iff le_rfl (Fold.depth b d)).mp (Fold.in_body.mp u)).le

theorem away (u : i ∈ Fold.Body b₀ a \ Fold.Core b₀ a) :
    i ≠ hub₀ := fun t => (mem_sdiff.mp u).2 (by rw [t];exact Fold.bottom b₀ a)

variable {alt : Alt A} {E₀ : Pullback F N} (w₀ : Tide x A τ f pay s Y alt E₀ 0)
    (broad : Branched.Rescan.Period.Bound.Broad N x)
include w₀ broad in
theorem entrant (u : i ∈ Fold.Body b₀ a \ Fold.Core b₀ a) :
    E₀ (entry b₀ a i) (axis F i) = axis F i := by
  obtain ⟨j,v,_,_,n⟩ := Fold.pale_child u
  rw [entry_side u]
  exact w₀.fixed b₀ broad v n

include o sum walk

theorem travel {r l : ℕ} (b : top₀ ≤ r) (v : r ≤ l) (y : l ≤ bot₀)
    (n : i ∈ base₀) : Travel x s E r l hub₀ i := by
  apply Travel.block o sum walk v
  intro d a t
  have p := b.trans a
  exact ⟨Fold.resident b₀ (Fold.wide p (t.le.trans y)),
    (Fold.resident b₀ (Fold.wide (Nat.le_succ_of_le p) (Nat.le_trans t y))).1,
    Fold.persists (Fold.in_core.mpr n) p (t.le.trans y)⟩

variable (cut₀ : Fold.top a ≤ t) (cut₁ : t ≤ Fold.bot a)
include cut₀ cut₁ in
theorem center :
    Travel x s E top₀ t hub₀ hub₀ :=
  travel o sum walk le_rfl cut₀ cut₁ (Fold.in_core.mp (Fold.bottom b₀ a))

include ws
theorem old (u : i ∈ Fold.Core b₀ a) :
    ∀ j, W i j ≠ 0 → Travel x s E top₀ bot₀ hub₀ j :=
  fun j h => Travel.body o sum walk (Fold.in_core.mpr ((ws i (Fold.in_core.mp u)).inside j h))

omit o sum walk in
theorem main : Local x s bot₀ base₀ hub₀ ink₀ := ws _ (Fold.in_core.mp (Fold.bottom _ _))

include cut₀ cut₁
theorem part :
    ∀ j, ink₀ j ≠ 0 → Travel x s E top₀ t hub₀ j :=
  fun j h => travel o sum walk le_rfl cut₀ cut₁ ((main ws).inside j h)

theorem towards :
    ∀ j, ink₀ j ≠ 0 → Travel x s E t bot₀ hub₀ j :=
  fun j h => travel o sum walk cut₀ cut₁ le_rfl ((main ws).inside j h)

theorem pin_cost :
    Below (wageOn N x t) (wageOn N x t hub₀) ink₀ (axis F hub₀) :=
  copy_shown (Flood.towards o sum walk ws cut₀ cut₁) (main ws).grade
    (travel o sum walk cut₀ cut₁ le_rfl (Fold.in_core.mp (Fold.bottom _ _)))

theorem pin_value : E t ink₀ = E bot₀ ink₀ :=
  copy_still (Flood.towards o sum walk ws cut₀ cut₁) (main ws).grade

end Flood
end NR15.Flag.Ordered

