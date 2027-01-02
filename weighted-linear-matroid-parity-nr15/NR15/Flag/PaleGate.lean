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

theorem mapped_cell (m : i ∈ Body p₀ q)
    (start : top q ≤ d) (stop : d ≤ bot q) (time : top q + e = top z + d) :
    σ i ∈ Level.cell y e (hub p₁ z) ↔ i ∈ Level.cell x d (hub p₀ q) := by
  have h : σ i ∈ region y (hub p₁ z,e) ↔ i ∈ region x (hub p₀ q,d) := by
    rw [← (v.corr p₀ p₁ g₀ a start stop time).space]
    constructor
    · intro h
      obtain ⟨j,b,t⟩ := mem_image.mp h
      have c : j ∈ Body p₀ q := in_body.mpr (within p₀ (in_body.mp (home p₀ q))
        (resident p₀ (wide start stop)) start (Set.mem_toFinset.mp b))
      exact v.inj p₀ p₁ g₀ a c m t ▸ b
    exact fun b => mem_image_of_mem _ b
  simpa [region] using h

theorem mapped_edge (m : i ∈ sat₀) : σ i ∈ sat₁ := by
  obtain ⟨h,b⟩ := mem_sdiff.mp m
  exact mem_sdiff.mpr ⟨by rw [← v.body p₀ p₁ g₀ a];exact mem_image_of_mem _ h,
    fun k => b (in_core.mpr ((v.mapped_cell p₀ p₁ g₀ a h (depth p₀ q) le_rfl
      (v.length p₀ p₁)).mp (in_core.mp k)))⟩

theorem relocate_edge : (sat₀).image σ = sat₁ := by
  ext l
  constructor
  · rintro h
    obtain ⟨i,u,rfl⟩ := mem_image.mp h
    exact v.mapped_edge p₀ p₁ g₀ a u
  intro h
  obtain ⟨b,c⟩ := mem_sdiff.mp h
  rw [← v.body p₀ p₁ g₀ a] at b
  obtain ⟨i,r,rfl⟩ := mem_image.mp b
  rw [← v.core p₀ p₁ g₀ a] at c
  exact mem_image_of_mem _ (mem_sdiff.mpr ⟨r,fun s => c (mem_image_of_mem _ s)⟩)

theorem same_gate (m : i ∈ sat₀) :
    top q + g₁₁ = top z + g₀₀ := by
  have l := limits m
  have d := v.length p₀ p₁
  let e := top z + (g₀₀-top q)
  have t : top q + e = top z + g₀₀ := by dsimp [e];omega
  have s := (mem_sdiff.mp m).1
  have a₁ := (v.mapped_cell p₀ p₁ g₀ a s (d:=g₀₀-1) (e:=e-1)
    (by omega) (by omega) (by omega)).mpr (continues m).1
  have b₁ := (gate_iff (by omega) (by omega)).mp a₁
  have k₁ := (v.mapped_cell p₀ p₁ g₀ a s l.1.le l.2 t).not.mpr (continues m).2.2
  have t₁ := mt (gate_iff (by omega) (by omega)).mpr k₁
  omega

end Lift
end NR15.Flag.Aux.Ridge
