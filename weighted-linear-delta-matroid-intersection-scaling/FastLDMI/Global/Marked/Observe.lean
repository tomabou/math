import FastLDMI.Global.Marked.Execute

/-! # Charging all fresh pairs at the start of a marked interval -/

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

def observe (b : Axis I) (s : I → Mark) (o : Finset I) := do
  let D ← Pulse.mask b (fun _ => ref true)
  Tier.Flux.revise b s D o

theorem observe_val (b : Axis I) (s : I → Mark) (o : Finset I) :
    (observe b s o).val = Chart.record s o := by
  funext i
  simp [observe,mask_val,Tier.Flux.revise_val,Tier.Flux.audit]

theorem observe_time (b : Axis I) (s : I → Mark) (o : Finset I) :
    (observe b s o).time ≤ 9+b.len*45 := by
  rw [observe,bind_time]
  have t := mask_le b (p:=fun _ => ref true) (n:=1) (fun _ => le_rfl)
  have m := Tier.Flux.revise_time b s (Pulse.mask b (fun _ => ref true)).val o
  omega

def raiseAll (b : Axis I) (w : I → ℤ) :=
  tab b fun i => do
    let z ← Pulse.read w i
    intAdd z 4

theorem raise_time (b : Axis I) (w : I → ℤ) :
    (raiseAll b w).time ≤ 4+b.len*11 :=
  tab_le b (n:=7) fun _ => le_rfl

def watch (b : Axis I) : Instruction T I K := fun y => do
  let s ← ref y.marks
  let o ← ref y.origin
  let c ← ref y.chart
  let A ← ref c.mat
  let u ← ref c.live
  let p ← ref c.price
  let w ← ref c.fee
  let a ← observe b s o
  let v ← raiseAll b w
  let d ← ref (Chart.mk A u v p)
  ref (Numeric.Face.mk d o a)

theorem watch_val (b : Axis I) (fresh : ∀ i, (y.marks i).seen = none) :
    (watch b y).val = y.watch univ := by
  simp only [watch,bind_val,ref_val,observe_val,Numeric.Face.watch,mem_univ,true_and,
    if_true,Mark.fresh,fresh]
  rfl

theorem watch_time (b : Axis I) (y : Numeric.Face T I K) :
    (watch b y).time ≤ 32+b.len*56 := by
  have t := observe_time b y.marks y.origin
  have p := raise_time b y.chart.fee
  simp only [watch,bind_time,bind_val,ref_time,ref_val]
  omega

end
end FastLDMI.Global.Marked
