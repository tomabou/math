import NR15.Flag.FloodTravel
/-! One compressed physical shear incorporates also the first
use of every white pair. Their adjusted prices start later. -/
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


def startAt (b : Level.Sound N x) (a : Fold.Slot x) (W : Fin N → Fin N → F) (i : Fin N) :=
  if Fold.bot a < Fold.gate b a i then W i else axis F i

def early (b : Level.Sound N x) (a : Fold.Slot x) (i : Fin N) :=
  wageOn N x (entry b a i) i + wageOn N x (entry b a i) (Fold.hub b a) -
    wageOn N x (Fold.bot a) (Fold.hub b a)

def bonus (b : Level.Sound N x) (a : Fold.Slot x) (W : Fin N → Fin N → F) (i : Fin N) :=
  if i = Fold.hub b a then 0 else
    debit x (Fold.top a) (entry b a i) (Fold.hub b a) (wageOn N x (entry b a i) i) (startAt b a W i)

def boost (b : Level.Sound N x) (a : Fold.Slot x) (W : Fin N → Fin N → F) (i : Fin N) :=
  if i = Fold.hub b a then W i else
    drift x (Fold.top a) (entry b a i) (Fold.hub b a) (W (Fold.hub b a))
      (wageOn N x (entry b a i) i) (startAt b a W i)

local notation "gate₀" => (entry b₀ a i)
local notation "head₀" => (startAt b₀ a W i)
local notation "tip₀" => (bonus b₀ a W i)
local notation "bus₀" => (boost b₀ a W i)
local notation "pre₀" => (wageOn N x gate₀ i)

theorem main_gate (u : i ∈ Fold.Core b₀ a) : head₀ = W i :=
  ite_eq_left ((Fold.gate_iff (Fold.depth b₀ a) le_rfl).mp (Fold.in_core.mp u))
theorem side_gate (u : i ∈ Fold.Body b₀ a \ Fold.Core b₀ a) : head₀ = axis F i :=
  ite_eq_right (Fold.limits u).2.not_gt

theorem early_eq (u : i ∈ Fold.Core b₀ a) :
    early b₀ a i = wageOn N x bot₀ i := by rw [early,entry_core u,add_sub_cancel_right]

include ws m
theorem basis : Local x s gate₀ all₀ i head₀ := by
  by_cases u : i ∈ Fold.Core b₀ a
  · rw [main_gate u,entry_core u]
    exact (ws i (Fold.in_core.mp u)).sub fun _ h =>
      Fold.persists (Fold.in_core.mpr h) le_rfl (Fold.depth b₀ a)
  rw [side_gate (mem_sdiff.mpr ⟨m,u⟩)]
  exact Local.axis (Fold.in_body.mp m)

include o sum walk

theorem law : ∀ j, head₀ j ≠ 0 → Travel x s E top₀ gate₀ hub₀ j := by
  by_cases u : i ∈ Fold.Core b₀ a
  · rw [main_gate u,entry_core u]
    exact old o sum walk ws u
  have y := mem_sdiff.mpr ⟨m,u⟩
  rw [side_gate y,entry_side y]
  intro j hj
  have e : j = i := by_contradiction fun n => hj (by simp [axis,n])
  rw [e]
  exact Travel.side o sum walk (Fold.in_body.mp m) (mt Fold.in_core.mpr u)

theorem paid_early (v : tip₀ ≠ 0) :
    i ≠ hub₀ ∧ wageOn N x bot₀ hub₀ ≤ early b₀ a i ∧ early b₀ a i ≤ cap x top₀ bot₀ hub₀ := by
  have d := basis ws m
  rw [bonus] at v
  split at v
  · exact (v rfl).elim
  next e =>
    obtain ⟨u,l⟩ := debit_range (law o sum walk ws m) d.grade d.shade v
    have h := (travel o sum walk (stay b₀ a m) (min_le_left ..) le_rfl
      (Fold.in_core.mp (Fold.bottom b₀ a))).rise
    unfold early cap at *
    exact ⟨e,by omega,by omega⟩

theorem pay_value : E top₀ bus₀ = E gate₀ head₀ - tip₀ • E bot₀ ink₀ := by
  have b := stay b₀ a m
  have c : gate₀ ≤ bot₀ := min_le_left ..
  have h := main ws
  by_cases e : i = hub₀
  · subst i
    rw [boost,bonus,ite_eq_left rfl,ite_eq_left rfl,zero_smul,sub_zero,
      main_gate (Fold.bottom b₀ a),entry_core (Fold.bottom b₀ a)]
    exact pin_value o sum walk ws le_rfl (Fold.depth b₀ a)
  rw [boost,bonus,ite_eq_right e,ite_eq_right e,
    drift_pull (center o sum walk b c) (law o sum walk ws m)
      (part o sum walk ws b c) (pin_cost o sum walk ws b c),
    pin_value o sum walk ws b c]

end Flood
end NR15.Flag.Ordered

