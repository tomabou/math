import FastLDMI.Numeric.Dispatch.BasicSum
import Mathlib.Data.Nat.Sqrt

/-!
# Scalar accounts for a digit

These numbers measure how many calls of various sizes actually occur.
They are distinct from the elapsed clock. The natural square root is used
only in the analysis. The upper-range formula is the D31 report in units
of n times the square-root dimension.
-/

open Finset LDMI LDMI.Check

namespace FastLDMI.Numeric.Dispatch

open Scaling

def root (d : ℕ) := d.sqrt + 1

def upper (M : ℕ) (r : Report) := M * (2*r.units+1+r.calls) + 2*r.flips

def below (M a : ℕ) (z : Zone) (e : Event) :=
  let cost := match z.cap with
    | some L => M * root L
    | none => M * (root e.width + a)
  cost + e.bill.up + e.bill.down

def stageWeight (M a : ℕ) (z : Zone) (e : Event) :=
  if z.high then upper M e.report else below M a z e

def stages (M a : ℕ) (z : Zone) (es : List Event) :=
  (es.map (stageWeight M a z)).sum

def weight (n M a : ℕ) (p : Panel) :=
  n + M + stages M a p.window.zone p.events

def whole (n M a : ℕ) (ps : List Panel) :=
  n + M + (ps.map (weight n M a)).sum

/-- Q separates the small range. Parameter a is the extra per-call
multiplier there. The allowance f absorbs their product relative to M. -/
structure Rate (M Q a f : ℕ) : Prop where
  pos : 0 < f
  low : Q*a ≤ f*M

variable {n M a f : ℕ} {z : Zone} {e : Event} {es : List Event}

theorem root_pos (d : ℕ) : 0 < root d := Nat.succ_pos _

theorem root_sq {d : ℕ} (h : 0 < d) : root d ^ 2 ≤ 4*d := by
  have := Nat.sqrt_le' d
  have := Nat.sqrt_le_self d
  rw [root,add_sq]
  omega

theorem stageWeight_least (M a : ℕ) (z : Zone) (e : Event) :
    M ≤ stageWeight M a z e := by
  unfold stageWeight
  split
  · unfold upper
    have h := Nat.mul_le_mul_left M (show 1 ≤ 2*e.report.units+1+e.report.calls by omega)
    omega
  · unfold below
    dsimp only
    cases z.cap with
    | none =>
      have h := Nat.mul_le_mul_left M (show 1 ≤ root e.width+a by unfold root; omega)
      simp only
      omega
    | some L =>
      have h := Nat.mul_le_mul_left M (root_pos L)
      simp only
      omega

theorem stages_least (M a : ℕ) (z : Zone) (es : List Event) :
    es.length*M ≤ stages M a z es := by
  induction es with
  | nil => simp
  | cons e es ih =>
    unfold stages at *
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.add_mul,Nat.one_mul]
    have := stageWeight_least M a z e
    omega

theorem weight_least (n M a : ℕ) (ps : List Panel) :
    (cycles ps+1)*M ≤ whole n M a ps := by
  suffices b : cycles ps*M ≤ (ps.map (weight n M a)).sum by
    rw [Nat.add_mul,Nat.one_mul,whole]; omega
  induction ps with
  | nil => simp [cycles]
  | cons p ps ih =>
    unfold cycles at *
    simp only [List.map_cons,List.sum_cons,Nat.add_mul,Nat.one_mul,weight]
    have := stages_least M a p.window.zone p.events
    omega

theorem bill_charges (es : List Event) :
    (es.map fun e => e.bill.up + e.bill.down).sum = (bill es).up + (bill es).down := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons,ih,bill,Bill.add]
    omega

theorem upper_stages (h : z.high = true) (M a : ℕ) (es : List Event) :
    stages M a z es = M * (2*tally Report.units (es.map Event.report) +
      (es.map Event.report).length + tally Report.calls (es.map Event.report)) +
      2*tally Report.flips (es.map Event.report) := by
  induction es with
  | nil => simp [stages]
  | cons e es ih =>
    have k : stages M a z (e::es) = upper M e.report + stages M a z es := by
      simp [stages,stageWeight,h]
    rw [k,ih]
    simp only [List.map_cons,List.length_cons,tally_cons,upper]
    ring

theorem lower_stages (h : z.high = false) (M a : ℕ) (es : List Event) :
    stages M a z es = (es.map (below M a z)).sum := by
  unfold stages stageWeight
  simp [h]

end FastLDMI.Numeric.Dispatch
