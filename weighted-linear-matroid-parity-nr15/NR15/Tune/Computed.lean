import NR15.Tune.Scale
import NR53.DelayWire
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tune

open NR53 NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type} {δ : ℝ}
  {i j k h m q n R w s y g u v r : ℕ} {t : Stage F}

namespace Design
variable (v₀ : Design)
local notation "Y₀" => v₀.Y R
local notation "P₀" => v₀.P R
local notation "g₀" => v₀.G R
local notation "C" => v₀.K
local notation "d₀" => v₀.d
local notation "D₀" => v₀.D
local notation "A₀" => v₀.a R w
local notation "H₀" => v₀.H R
local notation "M₀" => v₀.M R w

open NR15.Tenure
set_option maxRecDepth 5000
set_option maxHeartbeats 800000
variable {T : I → ℝ} {Q : I → ℕ} {x : I → X} {z u₀ s₁ : I → ℕ}
variable (b : Budget T) (l : ∀ i, (z i : ℝ) ≤ T i)
  (r₁ : Paced F x z T Q) (w₁ : Paced F x u₀ T Q) (a₁ : Paced F x s₁ T Q)
include b l r₁

theorem compute_Y : Paced F x (fun i => v₀.Y (z i)) T Q :=
  (r₁.thenPaid (paid_root .input b l (v₀.m+v₀.m+1))).thenFixed
    ((Fixed.num v₀.jump).times (Fixed.var.inc (.num 1))) b

theorem compute_P : Paced F x (fun i => v₀.P (z i)) T Q :=
  (v₀.compute_Y b l r₁).thenFixed (power .var 2) b

theorem compute_G : Paced F x (fun i => v₀.G (z i)) T Q :=
  (v₀.compute_P b l r₁).thenFixed ((Fixed.num v₀.K).times (power .var (v₀.D+2))) b

theorem compute_f : Paced F x (fun i => v₀.f (z i)) T Q :=
  (v₀.compute_G b l r₁).thenFixed (power .var 10) b

theorem compute_H : Paced F x (fun i => v₀.H (z i)) T Q :=
  ((v₀.compute_G b l r₁).pair r₁).thenFixed ((power .left 5).times .right) b

include a₁ in
theorem compute_N : Paced F x (fun i => v₀.N (z i) (s₁ i)) T Q :=
  ((v₀.compute_G b l r₁).pair a₁).thenFixed (((Fixed.num 100).times (power .left 10)).times .right) b

include w₁
theorem compute_a : Paced F x (fun i => v₀.a (z i) (u₀ i)) T Q :=
  ((v₀.compute_G b l r₁).pair w₁).thenFixed ((power .left 4).times .right) b

theorem compute_b : Paced F x (fun i => v₀.b (z i) (u₀ i)) T Q :=
  (v₀.compute_a b l r₁ w₁).thenFixed ((Fixed.var.inc (.num (8*d₀))).inc (.num 16)) b

theorem compute_B : Paced F x (fun i => v₀.B (z i) (u₀ i)) T Q :=
  ((v₀.compute_G b l r₁).pair w₁).thenFixed ((power .left 5).times .right) b

omit l in
theorem compute_side : Paced F x (fun i => side (z i) (u₀ i)) T Q :=
  (r₁.pair w₁).thenFixed ((Fixed.left.quot .right).inc (.num 1)) b

omit l in
theorem compute_cap : Paced F x (fun i => cap (z i) (u₀ i)) T Q :=
  (compute_side b r₁ w₁).thenFixed (Fixed.var.times .var) b

theorem compute_M (j : ℕ) : Paced F x (fun i => v₀.M (z i) (u₀ i) j) T Q :=
  (((v₀.compute_G b l r₁).pair (compute_side b r₁ w₁)).pair (v₀.compute_Y b l r₁)).thenFixed
    (((power Fixed.left.fst 2).times Fixed.left.snd).times (power .right j)) b

end Design

end NR15.Tune
