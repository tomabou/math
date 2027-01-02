import NR15.Flag.ParcelSignal

/-! The same bound pays each orientation of recursive replay. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Parcel
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R : ℕ}



open Sight Echo
variable {δ : ℝ} {u : Bool}

variable {n i j k t b l : ℕ}

def tax (δ : ℝ) (N R ℓ : ℕ) :=
  Echo.price δ (N,R,false) ℓ + Echo.price δ (N,R,true) ℓ

def fee (δ : ℝ) (a : Port F) := tax δ a.2.1.1 a.2.1.2.1 a.1.1.2
variable {p : Params} {ℓ : ℕ} (pos : 0 < δ)
include pos

theorem included (u : Bool) :
    Echo.price δ (N,R,u) ℓ ≤ tax δ N R ℓ := by
  cases u
  · exact le_add_of_nonneg_right (zero_le_one.trans (floor_price _ pos _))
  exact le_add_of_nonneg_left (zero_le_one.trans (floor_price _ pos _))

theorem enough (N R ℓ : ℕ) : 1 ≤ tax δ N R ℓ :=
  (floor_price _ pos _).trans (included pos false)

theorem sized :
    Echo.cost δ p ≤ tax δ p.1 p.2.1 ℓ :=
  (le_mul_of_one_le_left (zero_le_one.trans (floor_cost _ pos))
    (show 1 ≤ (ℓ:ℝ)+1 by simp)).trans (included pos p.2.2)

theorem covers : area p ≤ tax δ p.1 p.2.1 ℓ :=
  (Echo.cover pos _).2.1.trans (sized pos)

theorem flipped : area (flip p) ≤ tax δ p.1 p.2.1 ℓ :=
  covers (p:=flip p) pos

theorem flip_eval (a : Port F) :
    Echo.price δ (call a).1.1 (Echo.top (call a)) ≤ fee δ a :=
  included pos (!a.2.1.2.2)

theorem time (f : k ≤ quota p.2.1) : (k:ℝ) ≤ tax δ p.1 p.2.1 ℓ :=
  (size_le (p:=p) pos f).trans (sized pos)

end NR15.Flag.Ordered.Bottom.Pass.Parcel
