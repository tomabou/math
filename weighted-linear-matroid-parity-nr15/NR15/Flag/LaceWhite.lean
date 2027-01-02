import NR15.Flag.LaceEmpty
import NR15.Flag.BeamPale
/-! Public preloading obligations for the white pulse, including
both the stationary pivot and each freshly arrived pair. -/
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


variable {d₀ D₀ : Ledger F N L} {X : Fin d₀.n → Fin N → F}
    (v : Under x (Fold.bot a) (Fold.hub b₀ a) s d₀ X)
    (orig : AtCell x Y s (Fold.bot a) (Fold.hub b₀ a) d₀)
    {z₀ : Batch.Input F} {src : ℕ → L} (bill : Batch.Shape d₀ D₀ z₀ src)



open NR15.Flag.Numerical Aux Aux.Crossing Bundle

variable {D₁ : Mem (Sluice.Entry F)}
    {uid : Fin N → ℕ} {J₀ : ℕ → Fin N} {o₀ n₀ : ℕ}
    {X₀ Y₀ : ℕ → Beam.Surface F N} {α : Lace.Source F}
    {Ψ : ℕ → Lace.Dual F N} {j₁ K₁ r₁ : ℕ}
    (y₀ : Lace.View s uid n₀ D₁ (Beam.fill Y₀ (X₀ n₀) n₀) J₀ o₀ K₁ r₁ α Ψ)
    (series : Beam.Series s uid n₀ D₁ X₀ Y₀ J₀)
    (h₀ : Lace.sub o₀ α t)
    (test : j₁ ∈ Tile.names (Sluice.cols α.1.1))
    {E₀ : Pullback F N} {t₀ t₁ : ℤ} {M₀ : Mem ℕ}
local notation "φ" => Beam.probe s (Prod.fst (Prod.snd (Prod.fst α))) (Ψ j₁)
local notation "prepared₀" => (Lace.setup (Lace.page α) j₁)
local notation "pin₀" => (Prod.fst (Prod.snd (Prod.snd (D₁ t))))
local notation "c₀" => (Prod.fst (Prod.snd (Prod.fst α)))
local notation "source₀" => (Sluice.old (Prod.fst (Prod.fst α)) j₁)
local notation "dest₀" => (fore b₀ a W X bill)
local notation "opened₀" => (expandAt b₀ a E₀ W t₀)
local notation "ended₀" => (surface x E₀ top₀ hub₀ (boost b₀ a W) t₁)

include y₀ series h₀ test
theorem white_pin (phase : Y₀ t = opened₀)
    (pivot : J₀ t = hub₀) (p : pin₀ ∉ Tile.names α.2.1) :
    prepared₀ pin₀ = φ (E₀ bot₀ ink₀) := by
  rw [y₀.gauge series test h₀ p,phase,pivot]
  change φ (E₀ (entry b₀ a hub₀) (startAt b₀ a W hub₀)) = _
  rw [entry_core (Fold.bottom b₀ a),main_gate (Fold.bottom b₀ a)]

theorem white_pair (phase : Y₀ t = opened₀) (prior : (X₀ t).dom = base₀)
    (next : X₀ (t+1) = ended₀) (c : c₀ = false)
    (i : Fin D₀.n) (h : i.val < Batch.width z₀)
    {q₀ q₁ : Fin N} {w₁ : Batch.Fix F} (p : (Batch.run z₀).2 i.val = w₁)
    (e₀ : w₁.2.1 = q₀.val) (e₁ : w₁.2.2 = q₁.val)
    (lo : q₀ ∈ all₀ \ base₀) (hi : q₁ ∈ all₀ \ base₀)
    (f₀ : M₀ q₀.val = uid q₀) (f₁ : M₀ q₁.val = uid q₁)
    (w : Lace.writes α (Batch.base z₀+i.val) (Lace.pair M₀ (D₁ t) w₁)) :
    prepared₀ (Batch.base z₀+i.val) = φ (E₀ top₀ (dest₀ i)) := by
  rw [new_read bill h p e₀ e₁]
  have r := y₀.read_pair series test h₀ w (e₀ ▸ f₀ : M₀ w₁.2.1 = uid q₀)
    (e₁ ▸ f₁ : M₀ w₁.2.2 = uid q₁) (phase ▸ lo.1) (prior ▸ lo.2)
    (.inl c) (phase ▸ hi.1) (prior ▸ hi.2) (.inl c)
  rw [next] at r
  exact r

end Flood
end NR15.Flag.Ordered
