import FastLDMI.Blocking.Pipe.Wide.Switch

namespace FastLDMI.Blocking.Tree.Tier.Wide
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section
set_option synthInstance.maxSize 1800

open Sum Global.Finder Boarding
variable {K T I : Type} [Field K] [DecidableEq K] [Fintype T] [Fintype I]
  [DecidableEq T] [DecidableEq I] {N n i j k m w L t b a q C G p r : ℕ}
  {s : Global.Finder.Slots (Axes T I)} {H D E U Z : Finset (Axes T I)}
  {B : Matrix (Axes T I) (Axes T I) K} {x y z : Axes T I}
  {S R : Finset T} {o : Board T (Axes T I) N} {u v : Fin N}
  {Q W F J P : Finset (Fin N)}


open Board Tips
namespace Combined
variable {ll : Axis (Axes T I)} {tt : Axis T}
  {d : Curve.Sizes} {ω : BandInput.Swift.Reader} {θ : MM.Kernels} {X : Tools}
  {A : Mat (Axes T (Axes T I)) K} {E₀ : MM.Seed} {Z₀ : Format.Kit}
  {ε : ℝ}
variable {p₀ p₁ : Compressed.Catalog} {a₀ a₁ : ℝ}
open Scaling


theorem enlarged (h : 0 < ε) (a : 0 < a₀) (z : a₀+1001 ≤ a₁) (b : 0 < n) :
    fee a₀ ε n + 1000 ≤ fee a₁ ε n := by
  have p : 1 ≤ (n:ℝ)^ε := Real.one_le_rpow (by exact_mod_cast b) h.le
  have r := Nat.ceil_lt_add_one (show 0 ≤ a₀*(n:ℝ)^ε by positivity)
  have y := mul_le_mul_of_nonneg_right z (by positivity : 0 ≤ (n:ℝ)^ε)
  unfold fee
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  refine le_trans (b:=a₁*(n:ℝ)^ε) ?_ (Nat.le_ceil _)
  linarith

theorem pay (test : Test) (h : 0 < ε) (a : 0 < a₀) (z : a₀+1001 ≤ a₁)
    (b : 0 < n) (u : 0 < w) (l : t ≤ budget (fee a₀ ε n) n m w k) :
    charge test n G t ≤ budget (fee a₁ ε n) n m w k := by
  have f := Nat.mul_le_mul_right (n^2*w+n*m*k) (enlarged h a z b)
  have g : 0 < n^2*w+n*m*k := by positivity
  have v := Nat.le_mul_of_pos_right 1000 g
  rw [add_mul] at f
  unfold budget at *
  have := overhead test n G t
  omega

end Combined

end
end FastLDMI.Blocking.Tree.Tier.Wide
