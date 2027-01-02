import NR15.Tune.Absorb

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

structure Ready (δ : ℝ) : Prop where
  pos : 0 < δ
  small : δ ≤ 1/2
  deep : 4 ≤ D₀
  gain : 256 ≤ δ*D₀

theorem choose (n c : ℕ) (p : 0 < δ) (l : δ ≤ 1/2) :
    ∃ v₀ : Design, v₀.n = n ∧ v₀.c = c ∧ v₀.Ready δ := by
  obtain ⟨m,h⟩ := pow_unbounded_of_one_lt (max 4 (256/δ)) (by norm_num : (1:ℝ) < 2)
  replace h := h.le
  have x : (4:ℝ) ≤ ((2^m:ℕ):ℝ) := by
    push_cast
    exact (le_max_left ..).trans h
  have a := (div_le_iff₀ p).mp ((le_max_right ..).trans h)
  refine ⟨⟨n,m,c⟩,rfl,rfl,p,l,?_,?_⟩
  · change 4 ≤ 2^m
    exact_mod_cast x
  · change (256:ℝ) ≤ δ * ((2^m:ℕ):ℝ)
    push_cast
    rwa [mul_comm]

theorem saving (a : v₀.Ready δ) (pr : 0 < R) :
    (g₀:ℝ)^113 ≤ (↑(v₀.constant^113:ℕ):ℝ)*(Late.major R:ℝ)^δ :=
  v₀.absorb (le_trans (by decide) a.deep) pr (le_trans (by norm_num) a.gain)

end Design

end NR15.Tune
