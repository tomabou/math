import FastLDMI.GuardRows.Install
import FastLDMI.Window.Layering.Load
import FastLDMI.Window.Stride.Press

/-! Dense copying and the restricted pack performed by the window routines. -/

namespace FastLDMI.GuardRows
open LDMI Gliding Finset Steps
open MM (Result)
open scoped Matrix

noncomputable section
variable {V U K : Type}

open Arbor
variable [Field K]

def dense (v : Axis V) (r : V → Line V K) := Layering.Tables.square v (read r)

theorem dense_eq (v : Axis V) (r : V → Line V K) :
    dense v r = Layering.Tables.fresh v (view r) := by
  rw [dense,show read r = Pulse.cell (view r) from funext fun i => funext (read_eq r i)]
  rfl

variable [DecidableEq V]

def load (v : Axis V) (x : Store V K) (r : V → Line V K) : Result (Stride.Board V K) :=
  let f := dense v r
  let z := Layering.Tables.blank v
  let y := Spool.Twin.start v f.val z.val
  ⟨⟨Foil.plate x,y.value⟩,f.time+z.time+y.cost+40⟩

theorem load_eq (v : Axis V) (x : Store V K) (r : V → Line V K) (a : view r = x.B) :
    load v x r = Layering.load v x := by
  simp only [load,dense_eq,a]
  rfl

def cut (C : Finset V) (r : V → Line V K) (i j : V) : Result K :=
  if i ∈ C ∧ j ∈ C then
    let t := read r i j
    ⟨t.val,t.time+7⟩
  else ⟨0,14⟩

theorem cut_eq (C : Finset V) (r : V → Line V K) :
    cut C r = Spool.readCut C (view r) := by
  funext i j
  by_cases h : i ∈ C ∧ j ∈ C
  · simp only [cut,if_pos h,read_eq,Spool.readCut,Foil.inside,Matrix.of_apply]
    rfl
  · simp only [cut,if_neg h,Spool.readCut,Foil.inside,Matrix.of_apply]
    rfl

def prepare (v : Axis V) (p : Foil.Plate V K) (h k : V) (l : ℤ) (f : V → K)
    (o : Store V K) (r : V → Line V K) : Result (Stride.Press V K) :=
  let c := Spool.group v p.m h
  let u := Crown.groups v o.m c.value h
  let w := Spool.clip v c.value f
  let a := Spool.shear v false c.value h w.value
  let y := Spool.cut v p c.value o
  let z := Spool.pack v c.value u.value.2 (cut c.value r)
  ⟨⟨⟨c.value,h,l,k⟩,y.value,a.value,u.value.2,z.value⟩,
    c.cost+u.cost+w.cost+a.cost+y.cost+z.cost+68⟩

theorem prepare_eq (v : Axis V) (p : Foil.Plate V K) (h k : V) (l : ℤ) (f : V → K)
    (o : Store V K) (r : V → Line V K) (a : view r = o.B) :
    prepare v p h k l f o r = Stride.prepare v p h k l f o := by
  simp only [prepare,cut_eq,a]
  rfl

end
end FastLDMI.GuardRows
