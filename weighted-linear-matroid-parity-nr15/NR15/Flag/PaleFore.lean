import NR15.Flag.PaleBoost
import NR15.Flag.ChamberMarble
import NR15.Flag.WarmRelayed
import NR15.Flag.PaleDuplicate
import NR15.Flag.PaleDrift
import NR15.Flag.PaleGateRead
import NR15.Flag.FloodFlags
import NR15.Flag.WarmRows
import NR15.Flag.PaleSatellite
import NR15.Flag.BrinePair
import NR15.Flag.ClockPins
import NR15.Flag.PaleLayout
import NR15.Flag.MixUid
/-! The common portion of the two paths starts at position zero.
It has the same dimensions and number of stages in both frames. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands Finset NR15.Run
open NR53.Front (Cabinet)
open NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b N R H h : ℕ}
  {x : Cabinet F} {i j : Fin n}
  {q r s : Slot x} {p : Level.Sound n x}

variable {y : Cabinet F} {p' : Level.Sound m y} {z : Slot y}
    {σ : Fin n → Fin m} {u : Log} {Z : Set (Fin n)}
    {e g : ℕ}
    (p₀ : Level.Sound n x) (p₁ : Level.Sound m y)
    (g₀ : Ordered.Growing n x 0)
    (a : Retained x y u σ Z)

variable {z' : Slot y} (v : Lift p₀ p₁ u σ q z)

namespace Lift
include v g₀ a



open Ordered.Pale
local notation "core₀" => (NR15.Tier.Fold.Core p₀ q)
local notation "core₁" => (NR15.Tier.Fold.Core p₁ z)
local notation "sat₀" => (Body p₀ q \ core₀)
local notation "sat₁" => (Body p₁ z \ core₁)
local notation "g₀₀" => (gate p₀ q i)
local notation "g₁₁" => (gate p₁ z (σ i))


open Ordered
local notation "H₀" => (hub p₀ q)
local notation "H₁" => (hub p₁ z)

open NR53.Skew NR53.Skew.Hubs Ordered.Pale Wave
variable (c₀ : Wave.Sums n x) (c₁ : Wave.Sums m y)
    (full₀ : ∀ i : Fin n, Level.extent x i.val = Level.depth x i.val)
    (full₁ : ∀ i : Fin m, Level.extent y i.val = Level.depth y i.val)
    (lo : top q ≤ d) (hi : d ≤ bot q) (eq : top q+e = top z+d)
    {X W : Fin n → F} (body : ∀ i, X i ≠ 0 → i ∈ Body p₀ q)
    (room : ∀ i, X i ≠ 0 → d ≤ Level.extent x i.val)
include c₀ c₁ full₀ full₁

open Flood NR53.Wedge
variable {s₀ : Fin n → ℤ}
    {D₀ : Fin n → Fin n → F} {D₁ : Fin m → Fin m → F}
    (ws : Ordered.Physical x s₀ (bot q) (hub p₀ q) D₀)
    (phys : ∀ i ∈ NR15.Tier.Fold.Core p₀ q, D₁ (σ i) = send F σ (D₀ i))

variable {d₀ t₀ : Ledger F n (Fin k)} {d₁ t₁ : Ledger F m (Fin l)}
    {A : Fin d₀.n → Fin n → F} {B : Fin d₁.n → Fin m → F}
    {s₁ : Fin m → ℤ} {Z₀ Z₁ : Batch.Input F} {φ : ℕ → Fin k} {ψ : ℕ → Fin l}
    {Y : Publication F n (Fin k)}
    (under : Under x (bot q) (hub p₀ q) s₀ d₀ A)
    (bill : Batch.Shape d₀ t₀ Z₀ φ)
    (bill' : Batch.Shape d₁ t₁ Z₁ ψ)
    (outside : AtCell x Y s₀ (top q) (hub p₀ q) t₀)
    (copied : Cloned σ d₀ d₁)
    (same : Cloned σ t₀ t₁)
    (pairs : Batch.width Z₁ = Batch.width Z₀)
    (arms : ∀ (i : Fin d₀.n) (j : Fin d₁.n), i.val = j.val → B j = send F σ (A i))
    (prices : ∀ (i : Fin d₀.n) (j : Fin d₁.n), i.val = j.val → d₁.price j = d₀.price i)
include ws phys under bill bill' outside copied same pairs arms prices

theorem same_fore
    (i : Fin t₀.n) (j : Fin t₁.n) (e : i.val = j.val) :
    fore p₁ z D₁ B bill' j = send F σ (fore p₀ q D₀ A bill i) := by
  rcases Bundle.Fringe.Shape.locate bill i with h|⟨k,h⟩
  · rw [fore_new bill _ h,fore_new bill' _ (by rw [pairs,← e];exact h),same.atIdx _ _ e]
    exact v.same_extension p₀ p₁ g₀ a c₀ c₁ full₀ full₁ ws phys
      (fun j n => in_body.mpr (outside.zone _ _ n))
  let k' : Fin d₁.n := ⟨k.val,k.isLt.trans_eq copied.width⟩
  have f : j.val = Batch.width Z₁ + k'.val := by rw [pairs,← e];exact h
  rw [fore_old bill _ _ h,fore_old bill' _ _ f,oldArm,oldArm,arms k k' rfl,prices k k' rfl]
  exact v.drift_core p₀ p₁ g₀ a c₀ c₁ full₀ full₁ phys _ (under.loc k)

theorem aligned_roof (z₀ z₁ : ℤ) :
    Vessel.Aligned x σ (roof p₀ q D₀ A bill z₀) (roof p₁ z D₁ B bill' z₁) := by
  refine ⟨fun i h => ?_,?_⟩
  · exact v.same_boost p₀ p₁ g₀ a c₀ c₁ full₀ full₁ ws phys (in_body.mpr h)
  exact v.same_fore p₀ p₁ g₀ a c₀ c₁ full₀ full₁ ws phys under bill bill' outside
    copied same pairs arms prices

end Lift
end NR15.Flag.Aux.Ridge
