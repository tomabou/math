import FastLDMI.Global.Marked.Observe
import FastLDMI.Forward.Chart

/-! # Exchanging a saturated support and recording new membership signs -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Marked
open Numeric Numeric.Dynamic Polar Arbor Scaling
noncomputable section

variable {T I K W : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K]
    {A A' : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W}
    {y y' : Numeric.Face T I K} {F Q : Chart T I K}
    {X Y Z : Store (Axes T I) K} {L J G : Square T I K}
    {D : Distance.MatrixD (Axes T I) W}
    {N M u R τ fee g n : ℕ} {data : Data T I} {q : Cap}
    {t : Finset T} {d : Finset I}

open Pulse Tier.Panel

def change (a : Axis T) (b : Axis I) (A : Mat (Axes T I) K)
    (t : Finset T) (d : Finset I) : Instruction T I K := fun y => do
  let s ← ref y.marks
  let o ← ref y.origin
  let c ← ref y.chart
  let v ← Forward.update a b c A t d 4
  let r ← Tier.Install.delta b o d
  let u ← observe b s r
  ref (Numeric.Face.mk v r u)

theorem change_val (a : Axis T) (b : Axis I) (A : Mat (Axes T I) K)
    (t : Finset T) (d : Finset I) (y : Numeric.Face T I K) :
    (change a b A t d y).val = y.markedPivot A t d := by
  simp only [change,bind_val,ref_val,Forward.update_val,Tier.Install.delta_val,
    observe_val,Numeric.Face.markedPivot]

theorem change_time (a : Axis T) (b : Axis I) (A : Mat (Axes T I) K)
    (t : Finset T) (d : Finset I) (y : Numeric.Face T I K) :
    (change a b A t d y).time ≤ 50+a.len*26+b.len*77 := by
  have w := Forward.update_time a b y.chart A t d 4
  have u := Tier.Install.delta_time b y.origin d
  have v := observe_time b y.marks (y.origin ∆ d)
  simp only [change,bind_time,bind_val,ref_time,ref_val,Tier.Install.delta_val]
  omega

def move (h : Handler T I K) (A : Mat (Axes T I) K) (t : Finset T) (d : Finset I) :
    Job T I K :=
  fun X G L s p q => h.exchange X G L s p A t d q

end
end FastLDMI.Global.Marked
