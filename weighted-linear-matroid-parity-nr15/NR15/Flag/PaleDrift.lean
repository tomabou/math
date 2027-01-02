import NR15.Flag.WarmWage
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

theorem flow_at (b : i ∈ Body p₀ q) (l : top q ≤ d) (r : d ≤ Level.extent x i.val)
    (g : top q + e = top z + d) :
    flow y (σ i).val (top z) e = flow x i.val (top q) d := by
  induction d,l using Nat.le_induction generalizing e with
  | base =>
    have : e = top z := by omega
    rw [this]; simp only [flow,sub_self]
  | succ d h ih =>
    have u : top q + (e-1) = top z+d := by omega
    have b₁ : d < Level.depth x i.val := by rw [← full₀]; exact r
    have z₁ : e-1 < Level.extent y (σ i).val := by
      have := (v.linked p₀ p₁ g₀ a b).2
      omega
    have b₂ : e-1 < Level.depth y (σ i).val := by rw [← full₁];exact z₁
    calc
      _ = flow y (σ i).val (top z) (e-1+1) := by rw [show e-1+1 = e by omega]
      _ = _ := by
        rw [flow_step c₁ b₂,flow_step c₀ b₁,ih (Nat.le_of_succ_le r) u,
          (v.exact_layer p₀ p₁ g₀ a b h r u).2]

include lo eq body room
theorem same_probe :
    probe y (top z) e H₁ (send F σ X) = probe x (top q) d H₀ X := by
  apply localized (A:=(probe y (top z) e H₁).comp (send F σ))
    (B:=probe x (top q) d H₀)
    (show X ∈ zone F {i | X i ≠ 0} from zone_iff.mpr (fun i h => h))
  intro i h
  rw [LinearMap.comp_apply,send_axis,probe,probe,Probe.axisAt,Probe.axisAt]
  have f : (H₁).val = (σ i).val ↔ (H₀).val = i.val := by
    rw [v.pin,Fin.val_inj,Fin.val_inj]
    exact ⟨v.inj p₀ p₁ g₀ a (home p₀ q) (body _ h),congrArg _⟩
  simp only [atPos,f,v.flow_at p₀ p₁ g₀ a c₀ c₁ full₀ full₁ (body _ h) lo (room _ h) eq]

include hi
theorem same_drift (b : ℤ) :
    drift y (top z) e H₁ (send F σ W) b (send F σ X) =
      send F σ (drift x (top q) d H₀ W b X) := by
  have p := v.same_probe p₀ p₁ g₀ a c₀ c₁ full₀ full₁ lo eq body room
  have h := home p₀ q
  have r : d < Level.extent x (H₀).val :=
    vicinity p₀ (resident p₀ (wide lo hi)) (wide lo hi)
  have f : Pale.cap y (top z) e H₁ = Pale.cap x (top q) d H₀ := by
    rw [Pale.cap,Pale.cap,v.pin]
    have q₁ := v.top_wage p₀ p₁ g₀ a h
    have q₂ := v.wage p₀ p₁ g₀ a h lo r.le eq
    change 2 * Slice.wage y (top z) (σ H₀).val - Slice.wage y e (σ H₀).val = _
    rw [← q₁,← q₂];rfl
  have l : send F σ X H₁ = X H₀ := by
    rw [v.pin]
    exact send_at (v.inj p₀ p₁ g₀ a) (zone_iff.mpr body) h
  simp only [drift,carry,debit,p,l,f,map_add,map_smul,map_sub,send_axis]
  rw [v.pin]

end Lift
end NR15.Flag.Aux.Ridge
