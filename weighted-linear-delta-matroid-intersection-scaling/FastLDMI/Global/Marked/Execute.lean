import FastLDMI.Global.Marked.Store

/-! # A common metered wrapper for ordinary and marked repricing -/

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

abbrev Job (T I K : Type) := Store (Axes T I) K → Square T I K → Mat (Axes T I) K →
  Finset T → Pay T I → Pay T I → Pulse (State T I K)

abbrev Instruction (T I K : Type) := Numeric.Face T I K → Pulse (Numeric.Face T I K)

def request (f : Job T I K) (X : Store (Axes T I) K) (G : Square T I K)
    (y y' : Numeric.Face T I K) :=
  f X G y.chart.mat y.chart.live (plant y.chart).pay (plant y'.chart).pay

def execute (v : Axis (Axes T I)) (b : Axis I) (α : I → ℤ) (f : Job T I K)
    (o : Instruction T I K) (x : Band T I K) := do
  let p ← load b α x
  let y ← Pulse.fst p
  let s ← Pulse.snd p
  let X ← Pulse.fst s
  let G ← Pulse.snd s
  let C ← ref y.chart
  let A ← ref C.mat
  let u ← ref C.live
  let z ← o y
  let D ← ref z.chart
  let k ← pay v C
  let m ← pay v D
  let a ← f X G A u k m
  writeBack x z a

variable {o : Instruction T I K}

theorem execute_val (v : Axis (Axes T I)) (b : Axis I)
    (f : Job T I K) (s : Numeric.Valid A α B y) (r : (o y).val = y')
    (X : Store (Axes T I) K) (G : Square T I K) :
    let a := request f X G y y'
    (execute v b α f o (raw y X G)).val = raw y' a.val.1 a.val.2 := by
  simp only [execute,bind_val,load_val b s,ref_val,Pulse.fst,Pulse.snd,r,pay_val,write_val]
  rfl

theorem execute_time (v : Axis (Axes T I)) (b : Axis I)
    (f : Job T I K) (s : Numeric.Valid A α B y) (r : (o y).val = y')
    (X : Store (Axes T I) K) (G : Square T I K) :
    (execute v b α f o (raw y X G)).time ≤
      150+b.len*41+v.len*26+(o y).time+(request f X G y y').time := by
  have t := load_time b α (raw y X G)
  have k := pay_time v y.chart
  have m := pay_time v y'.chart
  simp only [execute,bind_time,bind_val,load_val b s,ref_val,ref_time,Pulse.fst,Pulse.snd,r,pay_val,
    write_time,request]
  omega

end
end FastLDMI.Global.Marked
