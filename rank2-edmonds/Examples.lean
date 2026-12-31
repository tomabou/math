import Rank2.Device.Serialize.Tables
import Rank2.OnlineWeight.Speed
import Rank2.UniformExtension.Seven
import Rank2.OnlineSecant.Resolve
import Rank2.OnlineFast.LabelBound
import Rank2.OnlineFast.Separate
import Rank2.OnlineMerge.Pair
import Rank2.OnlineMerge.Many
import Rank2.OnlineMatrix.Powers
import Rank2.Resize.Short
import Rank2.Dense.Executable
import Mathlib.FieldTheory.Finite.Basic

/-! Executable tests. The last three numbers are actual primitive work,
static upper bound for the reference path, and peak height. -/
set_option autoImplicit false
namespace Rank2.Examples

def tiny {K : Type} [Field K] [DecidableEq K] {n p m : ℕ}
    (a : Data n p m K) (h : K → ℕ) (full : Bool) :
    ℕ × List Bool × ℕ × ℕ × ℕ :=
  let r := (program 999 n p m full).run h a
  (r.val.1,(List.finRange m).map r.val.2,r.work,Reference.meter n p m full,r.peak)

/-- diag(x₀+x₁,x₀+x₂). -/
def twoAnswers : Data 2 2 3 ℚ :=
  (fun _ _ => 0,
   fun k i j => if i = j ∧ (k.val = 0 ∨ k.val = i.val+1) then 1 else 0,
   fun _ i j => if i = j then 1 else 0)

/-- diag(x,1+x) in characteristic two. -/
def binary : Data 2 2 1 (ZMod 2) :=
  (fun i j => if i = 1 ∧ j = 1 then 1 else 0,
   fun _ i j => if i = j then 1 else 0,
   fun _ i j => if i = j then 1 else 0)

def zero : Data 2 2 1 ℚ :=
  (fun _ _ => 0,fun _ _ _ => 0,fun _ _ _ => 0)

def constant : Data 2 2 0 ℚ :=
  (fun _ _ => 3/7,Fin.elim0,Fin.elim0)

def noRows : Data 0 2 1 ℚ :=
  (Fin.elim0,fun _ => Fin.elim0,fun _ _ _ => 1)

#eval tiny twoAnswers bits false
#eval tiny twoAnswers bits true
#eval tiny binary (fun _ => 0) true
#eval tiny zero bits true
#eval tiny constant bits true
#eval tiny noRows bits true

def check {K : Type} [Field K] [DecidableEq K] {n p m : ℕ}
    (a : Data n p m K) (h : K → ℕ) (rank : ℕ) (mask : List Bool) : Bool :=
  let (r,l,u,w,_) := tiny a h true
  r == rank && l == mask && decide (u ≤ w) &&
    decide (w ≤ Reference.limit 4096 n p m)

#guard check twoAnswers bits 2 [false,true,true]
#guard check binary (fun _ => 0) 2 [true]
#guard check zero bits 0 [false]
#guard check constant bits 1 []
#guard check noRows bits 0 [false]


open Audit.Dense

/-- One rank-two dense block with a zero in its first pivot position. -/
def denseInput : Buffers 2 2 1 ℚ :=
  fun k i j => if k.val = 1 ∧ i ≠ j then 5/7 else 0

def denseReport (a : Buffers 2 2 1 ℚ) :=
  let r := (Audit.Dense.generate 999 2 2 1 true).run bits a
  (r.val.1,(List.finRange 1).map r.val.2,r.work,r.peak)

#eval denseReport denseInput
#eval denseReport 0
#guard (denseReport denseInput).1 == 2
#guard (denseReport denseInput).2.1 == [true]
#guard (denseReport 0).2.1 == [false]
#guard (denseReport 0).2.2.1 >= 2*2*2

open Synth

/-- Universal decision tests include a possible counterexample in a
proper extension, a pole, and an exceptional characteristic. -/
def odd : Fml := .not (.eq (.add .one .one) .zero)
def away : Fml := .not (.eq (.add (.mul (.var 0) (.var 0)) .one) .zero)
def reciprocal : Fml := .or (.eq (.var 0) .zero)
    (.eq (.mul (.var 0) (.inv (.var 0))) .one)
#guard !Eliminate.valid false odd
#guard Eliminate.valid true odd
#guard !Eliminate.valid true away
#guard Eliminate.valid false reciprocal

/-- Exercise the synthesizer independently of the short reference path.
The rank of one unknown scalar requires exactly one test. -/
def scalarStrategy (w : ℕ) :=
  (strategy 1 1 0 false w 0).isSome
#eval (scalarStrategy 0,scalarStrategy 1)
#guard !scalarStrategy 0
#guard scalarStrategy 1

/-- Two copies of a nonzero coefficient and a final zero. -/
def repeated : Data 1 1 3 ℚ :=
  (fun _ _ => 0,fun i _ j => if j.val=0 ∧ i.val≠2 then 1 else 0,fun _ _ _ => 1)

def generated {n p m : ℕ} (x : Data n p m ℚ) :=
  let r := Resize.grid UniformExtension.blocks ℚ bits x
  (r.val.1,(List.finRange m).map r.val.2,r.work,r.peak)

#eval generated repeated
#guard (generated repeated).2.1 == [false,true,false]


end Rank2.Examples
/-! Online multiplication and inversion, polynomial products,
multipoint evaluation, and determinant coefficients. -/
namespace Rank2.Online
open UniformExtension Rank2.Online.Ordinal
def X : Store Bool (Store Bool ℚ) :=
  (Listing.collect fun i => Listing.collect fun j =>
    Run.step (if i=j then (2:ℚ) else 1)).val
def mEC : EC (product blocks 2 Bool Bool Bool) 128 0 := by emit_ec [@Ordinal.mul]
def gEC : EC (inverse blocks 2 Bool Bool) 128 0 := by emit_ec [@Ordinal.gauss]
def answer :=
  let p := mEC.run bits (X,X)
  let q := gEC.run bits X
  let atCell (t : Store Bool (Store Bool ℚ)) (i j : Bool) :=
    ((t.read i).val.read j).val
  (atCell p.val false false, atCell p.val false true, q.val.1,
    atCell q.val.2 true false, atCell q.val.2 true true,p.work,q.work,p.peak,q.peak)
#eval answer
#guard (answer.1, answer.2.1, answer.2.2.1,answer.2.2.2.1,answer.2.2.2.2.1) =
  ((5:ℚ), (4:ℚ), 2,(-1:ℚ)/3,(2:ℚ)/3)
end Rank2.Online

namespace Rank2.OnlineFast.Demo
open Online
def vec {m : ℕ} (x : Fin m → ℚ) : Store (Fin m) ℚ :=
  (Listing.collect fun i => Run.step (x i)).val
def readAll {I : Type} {m : ℕ} (v : Store (Fin m) I) :=
  List.ofFn fun i => (v.read i).val
def sample :=
  let z := vec (fun i : Fin 4 => (i.val:ℚ))
  let x := vec (fun i : Fin 2 => if i.val%2=0 then 2 else 1)
  let a := vec (fun i : Fin 2 => if i.val=3 then 0 else i.val+1)
  let b := vec (fun _ : Fin 2 => 1)
  let p := (convEC 2 4 2 (by decide)).run bits (z,a,b)
  let q := (multiEC (k:=2) (by decide) 4 2 ⟨1,rfl⟩).run bits (z,x,a)
  (readAll p.val,readAll q.val,p.work,q.work,p.peak,q.peak)
#eval sample
#guard sample.1 == [1,3,2,0] && sample.2.1 == [5,3]
end Rank2.OnlineFast.Demo

open Rank2
namespace Rank2.OnlineMerge.Demo
open Online Merge
def sample :=
  let xs := (Listing.collect fun _ : Fin 1 => Run.step (0:ℚ)).val
  let ys := (Listing.collect fun _ : Block 1 2 => Run.step (0:ℚ)).val
  let M := (Listing.collect fun i : Block 1 2 => Listing.collect fun j : Block 1 2 =>
    Run.step (if i=j then (2:ℚ)+i.2.val else 0)).val
  let r := rankTwo.read.run bits ((xs,M),1,ys,ys)
  (List.ofFn fun i => (r.val.read i).val, r.work, r.peak)
#eval sample
#guard sample.1 == [1,-5,6,0]
end Rank2.OnlineMerge.Demo

namespace Rank2.OnlineBool
open Online UniformExtension
def flags (f : Fin 2 → Fin 2 → Bool) : Store (Fin 2) (Store (Fin 2) Bool) :=
  (Listing.collect fun i => Listing.collect fun j => Run.step (f i j)).val
def checkProduct :=
  let e := flags fun i j => decide (i ≠ j)
  let f := flags fun i j => decide (i ≤ j)
  let t := (productEC blocks 2 (by decide : 4096 ≤ 4096)).run (K:=ℚ) bits (e,f)
  let get (i j : Fin 2) := ((t.val.read i).val.read j).val
  ([get 0 0,get 0 1,get 1 0,get 1 1],(modulus 2).val,t.work,t.peak)
#eval checkProduct
#guard checkProduct.1 = [false,true,true,true]
end Rank2.OnlineBool
namespace Rank2.OnlineWeight
open Online UniformExtension
def trial :=
  let o : Fin 1 := 0
  let x := (Listing.collect (I:=Fin 2) fun i => Run.step (i.val:ℚ)).val
  let v := (Listing.collect (I:=Fin 1) fun _ =>
    Listing.collect (I:=Fin 1) fun _ => Listing.collect (I:=Fin 2) fun _ =>
      Listing.collect (I:=Fin 2) fun _ => Run.step (0:ℚ)).val
  let t := (runEC blocks (k:=2) (by decide) 2 o .full).run (K:=ℚ) bits (x,v)
  (t.val,t.work,t.peak)
#eval trial
#eval List.map (fun m => ((fourth m).val,(fourth m).work)) [0,14,15,78,79,80,81,254,255]
end Rank2.OnlineWeight

namespace Rank2.OnlineSecant.Test
open Forest.Secant
def plane : Scene 5 :=
  ⟨fun i => decide (1 ≤ i.val), #v[none,some ⟨0,2⟩,none,none,some ⟨1,3⟩]⟩
def step :=
  let x := frame plane
  let y := bisectFrame x.val
  let b := narrowed x.val y.val.lo fun i => decide (i.val < 4)
  (x.val.ids,x.val.lines,b.val.ids,b.val.lines,b.val.size,x.work+y.work+b.work)
#eval step
#guard step.1 == [1,4]
#guard step.2.2.1 == [1]
#guard step.2.2.2.1 == [1,2]
#guard step.2.2.2.2.1 == 4
end Rank2.OnlineSecant.Test

namespace Rank2.Device.Serialize.Demo

/-- Test a signed tensor and reject an extra trailing word. -/
def config : UniformMM.Config :=
  ⟨3,1,1,1,1, #v[#v[#v[4]]], #v[#v[#v[-3]]], #v[#v[#v[0]]]⟩

/-- One row for testing the syntax, without a six-site validity claim. -/
def row : Raw :=
  ⟨3,1,1,#v[.fault 1 2 3 4 (.inl 0) (.inr ())],
    #v[.add (.int (-3)) (.times (.int 4) (.inl (2 : Fin 6)))],#v[#v[3,1,3,2,0,0]]⟩

def roundTrips :=
  let x := putConfig config
  let y := putRaw row
  ((getConfig x).map putConfig == some x,
   (getRaw y).map putRaw == some y,
   (getConfig (x ++ [0])).isNone)
#eval roundTrips
#guard roundTrips == (true,true,true)
end Rank2.Device.Serialize.Demo
