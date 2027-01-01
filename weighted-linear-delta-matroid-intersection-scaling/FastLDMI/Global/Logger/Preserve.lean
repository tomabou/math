import FastLDMI.Global.Logger.Motions

/-! # Every complete digit preserves the seed reference -/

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


variable {route : Route m} {w : Window} {c : Choice}

theorem find (p : (engine cpu).Search zone x y cost) : Same x y := by
  cases p with | go v a => exact Eq.trans (align a) (preserves v)

theorem pick (p : (engine cpu).Pick zone x y route cost) : Same x y := by
  cases p with
  | special s _ => exact preserves s
  | common s _ c => exact Eq.trans (common c) (preserves s)

theorem follow (p : (engine cpu).After zone x c y route cost) : Same x y := by
  cases p with
  | cut | retry => rfl
  | choose c => exact pick c

theorem stage (p : (engine cpu).Stage w x y route cost) : Same x y := by
  cases p with | go s a => exact Eq.trans (follow a) (find s)

theorem loop (p : (engine cpu).Loop w x y route cost) : Same x y := by
  induction p with
  | stop a _ => exact stage a
  | next a _ b => exact Eq.trans b (stage a)

theorem opening (p : (engine cpu).Opening x y cost) : Same x y := by
  cases p with
  | plain _ a => exact preserves a
  | marked _ a b => exact (preserves b).trans (preserves a)

theorem finish (p : (engine cpu).Finish route x y cost) : Same x y := by
  cases p with
  | cut a => exact preserves a
  | special a b => exact Eq.trans (individual b) (preserves a)

theorem epoch (p : (engine cpu).Epoch x y cost) : Same x y := by
  cases p with | go a b c => exact Eq.trans (finish c) (Eq.trans (loop b) (opening a))

theorem rounds (p : (engine cpu).Rounds x y cost) : Same x y := by
  induction p with
  | done => rfl
  | more _ a _ b => exact Eq.trans b (epoch a)

theorem digit (p : (engine cpu).Digit x y cost) : Same x y := by
  cases p with | go a b => exact Eq.trans (rounds b) (align a)

end
end FastLDMI.Global.Logger
