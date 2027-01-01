import FastLDMI.Global.Logger.Action

/-! # Retention through movement and local width queries -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Logger
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  TS2.Recursive
noncomputable section

set_option synthInstance.maxSize 2300
variable {K : Type} [Field K] [DecidableEq K] {m i N D n h u α f : ℕ}
    {p : Bank m i K} {v : Vouchers} {k : Prices}
    {ε a b c d : ℝ} {G : MM.Kernels}

open Action Pulse Numeric.Machine Engine
variable {t : ℕ} {I : Type} [Fintype I] [DecidableEq I] {cpu : Machine t m I K}
    {x y : Global.Frame t m I K} {s : State t m I K}
    {r r' : Runtime (Fin t) I K (Fin m)} {q : Request (Fin t) (Fin m)}
    {B : HeapTree t m} {P : Mask m} {cost : Clock} {zone : Zone}


def Same (x y : Global.Frame t m I K) := y.raw.raw.seed = x.raw.raw.seed

variable {c : ℕ} {d : Fin m → ℕ} {ind : Bool} {L : Option ℕ}

theorem align (p : (engine cpu).Align x y cost) : Same x y := by
  cases p with | go a => exact preserves a

theorem ask (p : (engine cpu).Ask P ind L x y d cost) : Same x y := by
  cases p with | go a => exact preserves a

theorem up (p : (engine cpu).Up P ind d x y cost) : Same x y := by
  cases p with | go a => exact preserves a

theorem trial (p : (engine cpu).Trial zone P x y d cost) : Same x y := by
  cases p with
  | unit => rfl
  | small _ _ a => exact ask a
  | medium _ _ p a => exact Eq.trans (ask a) (preserves p)

theorem common (p : (engine cpu).Common zone P x y cost) : Same x y := by
  cases p with
  | go t u a => exact Eq.trans (align a) (Eq.trans (up u) (trial t))

theorem individual (p : (engine cpu).Individual P x y cost) : Same x y := by
  cases p with
  | go t u m a => exact Eq.trans (align a) ((preserves m).trans (Eq.trans (up u) (ask t)))

end
end FastLDMI.Global.Logger
