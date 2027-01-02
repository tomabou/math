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

include phys in
theorem drift_core (b : ℤ) (f : ∀ i, X i ≠ 0 → i ∈ Level.cell x (bot q) H₀) :
    drift y (top z) (bot z) H₁ (D₁ H₁) b (send F σ X) =
      send F σ (drift x (top q) (bot q) H₀ (D₀ H₀) b X) := by
  have h : D₁ H₁ = send F σ (D₀ H₀) := by rw [v.pin]; exact phys _ (bottom _ _)
  rw [h]
  exact v.same_drift p₀ p₁ g₀ a c₀ c₁ full₀ full₁ (depth p₀ q) le_rfl (v.length p₀ p₁)
    (fun i l => shrink _ _ (in_core.mpr (f i l))) (fun i l =>
      (vicinity p₀ (f i l) (wide (depth p₀ q) le_rfl)).le) b

include ws phys
theorem same_boost (f : i ∈ Body p₀ q) :
    boost p₁ z D₁ (σ i) = send F σ (boost p₀ q D₀ i) := by
  have hh := phys _ (bottom p₀ q)
  by_cases p : i = H₀
  · subst i
    rw [boost,boost,ite_eq_left (show σ H₀ = H₁ from v.pin.symm),ite_eq_left rfl,hh]
  have p' : σ i ≠ H₁ := by
    rw [v.pin]
    exact fun e => p (v.inj p₀ p₁ g₀ a f (home p₀ q) e)
  rw [boost,boost,ite_eq_right p',ite_eq_right p]
  by_cases h : i ∈ core₀
  · have c : σ i ∈ core₁ := by rw [← v.core p₀ p₁ g₀ a];exact mem_image_of_mem _ h
    have w : wageOn m y (bot z) (σ i) = wageOn n x (bot q) i := (v.bottom_wage p₀ p₁ g₀ a h).symm
    rw [entry_core h,entry_core c,main_gate h,main_gate c,w,phys _ h]
    exact v.drift_core p₀ p₁ g₀ a c₀ c₁ full₀ full₁ phys _ (ws _ (in_core.mp h)).inside
  have t := mem_sdiff.mpr ⟨f,h⟩
  have c := v.mapped_edge p₀ p₁ g₀ a t
  obtain ⟨l,r⟩ := limits t
  have b : D₁ H₁ = send F σ (D₀ H₀) := by rw [v.pin];exact hh
  have w : wageOn m y g₁₁ (σ i) = wageOn n x g₀₀ i :=
    (v.twin_gate p₀ p₁ g₀ a t (fun _ _ => 0) (fun _ _ => 0)).1
  rw [entry_side t,entry_side c,side_gate t,side_gate c,w,b,← send_axis (F:=F) σ]
  apply v.same_drift p₀ p₁ g₀ a c₀ c₁ full₀ full₁ l.le r (v.same_gate p₀ p₁ g₀ a t)
  · intro j w
    have : j = i := by_contradiction fun ne => w (by simp [axis,ne])
    exact this.symm ▸ f
  intro j w
  have : j = i := by_contradiction fun ne => w (by simp [axis,ne])
  subst j
  have b₀ := vicinity p₀ (continues t).1 (wide (p:=p₀) (q:=q) (by omega) (by omega))
  omega

theorem same_extension (f : ∀ i, X i ≠ 0 → i ∈ Body p₀ q) :
    Wedge.extend (boost p₁ z D₁) (send F σ X) = send F σ (Wedge.extend (boost p₀ q D₀) X) := by
  apply localized (A:=(Wedge.extend (boost p₁ z D₁)).comp (send F σ))
    (B:=(send F σ).comp (Wedge.extend (boost p₀ q D₀)))
    (show X ∈ zone F (↑(Body p₀ q) : Set (Fin n)) from zone_iff.mpr f)
  intro i h
  rw [LinearMap.comp_apply,LinearMap.comp_apply,send_axis,extend_axis,extend_axis]
  exact v.same_boost p₀ p₁ g₀ a c₀ c₁ full₀ full₁ ws phys h

end Lift
end NR15.Flag.Aux.Ridge
