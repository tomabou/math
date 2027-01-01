import FastLDMI.Audit.Peak.Train
import FastLDMI.Blocking.Pipe.Tier.LiteWarmup

/-!
# Separating the inventory allowance from the rest of the real reset

The inequality leaves the table initialization and the per-layer
record allocation charged. No part of these costs funds the scan.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
open LDMI Micro Arms.Dag Spool Control FastLDMI.Steps
noncomputable section

open Flow
variable {n : ℕ} {X K : Type} [LinearOrder X] [Fintype X] [Field K] [DecidableEq K]
    {w : Zone (Fin n) X K} {q : Room w.plan.slot}
    {L : Finset (Fin n)} {hs : List (Finset (Fin n))}

def untouched (w : Zone (Fin n) X K) {q : Room w.plan.slot} (μ : List X) :
    {L : Finset (Fin n)} → {hs : List (Finset (Fin n))} → TrackList w q L hs → ℕ
  | _,_,.last _ _ => formNode 4 + produce 2
  | L,H::_,.next _ v =>
    Station.installCost (Station.use ((w.atLive L).slab H) 0) q μ + untouched w μ v +
      localOps 8 1 20

theorem reset_bound (A : Fin n → Fin n → K) (μ : List X) (D : Type)
    (v : TrackList w q L hs) (o : w.plan.row = numericOrder n)
    (width : ℕ) (old : Fin n → Option (ℕ × ℕ)) :
    (train width old w.sources hs).events.length + untouched w μ v ≤
       (Hardware.wake w A μ D v).cost := by
  induction v with
  | last =>
    have e := (enumeration w.sources width old).2.2
    rw [←o] at e
    simp only [Hardware.wake,untouched,train,List.length_append,List.length_cons,List.length_nil]
    change _ ≤ 1 + 5 + _ + _ + _
    omega
  | @next L H hs b v ih =>
    have e := (enumeration H width old).2.2
    rw [←o] at e
    simp only [Hardware.wake,untouched,train,List.length_append,List.length_cons,List.length_nil]
    change _ ≤ _ + 5 + _ + 9 + _ + _
    omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
