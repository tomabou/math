import FastLDMI.Audit.Mass.Install
import FastLDMI.Audit.History.Envelope

/-! # Matching a specific update to the recorded command -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Audit.Mass
open Scaling Numeric Numeric.Dispatch Numeric.Dynamic Polar Arbor Tier Tier.Panel
  Tier.Install Tier.Service Tier.Tail Distance Gliding.Numeral Global Global.Covered
  Global.Action Pulse Numeric.Machine
noncomputable section

set_option maxHeartbeats 330000
set_option synthInstance.maxSize 2700
set_option maxRecDepth 3900

variable {t m : ℕ} {K I : Type} [Field K] [DecidableEq K] [Fintype I] [DecidableEq I]
    {p : Global.Machine t m I K} {v : Vouchers} {k : Global.Prices}
    {A : Mat (Axes (Fin t) I) K} {b : I → ℤ} {z : Zone}
    {x : Global.Frame t m I K} {y : Global.State t m I K}
    {q : Request (Fin t) (Fin m)} {P : Finset (Fin m)} {d : Fin m → ℕ} {c j B : ℕ}
    {l : Dual.Limits}

def gauge (x : Global.State t m I K) := mass x.raw.mem.snap.tree.q

theorem gauge_nonneg (x : Global.State t m I K) : 0 ≤ gauge x := nonneg _

theorem compare_run {r : Runtime (Fin t) I K (Fin m)}
    (bank : Global.Covered p v k) (exec : (engine p).call x q y c)
    (specific : command p x.tree x.raw.raw q r j) :
    gauge y = mass r.mem.snap.tree.q := by
  have a : (engine p).call x q (Global.labeled p x.raw.label r q) (16+j) :=
    Global.graph x specific rfl
  exact congrArg gauge (bank.det exec a).1

theorem observe_fee (a : Scaling.Mark) (b : ℤ) (t : Bool) (h : |Scaling.price b a.z| ≤ B) :
    |Scaling.price b (a.update t).z| ≤ (B:ℤ) + 4 := by
  unfold Scaling.price at *
  have s := abs_le.mp h
  rw [Scaling.Mark.update]
  split
  · cases t <;> simp only [Bool.false_eq_true,if_false,if_true] <;>
      exact abs_le.mpr (by constructor <;> omega)
  exact h.trans (by omega)

theorem observation (g : (engine p).Good x A b) (fees : Dual.Frame l (engine p) x)
    (limit : History.Small l B) (o C : Finset I) (i : I) :
    |Tier.weight x.raw.raw.digits (({x.raw.label with origin := o}).watch C).marks i| ≤
      (B:ℤ) + 4 := by
  have w := engine_good g
  have h : |x.raw.label.chart.fee i| ≤ (B:ℤ) := (fees.fees i).trans limit.fee
  rw [show x.raw.label.chart.fee = _ from w.2.signs,LDMI.change] at h
  have r : |Scaling.price (x.raw.raw.digits i) (x.raw.label.marks i).z| ≤ B := by
    split at h
    · rw [abs_neg] at h
      exact h
    exact h
  simp only [Tier.weight,Scaling.marked,Face.watch,Chart.record]
  split
  · exact observe_fee _ _ _ r
  exact r.trans (by omega)


end
end FastLDMI.Audit.Mass
