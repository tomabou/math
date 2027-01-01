import FastLDMI.Blocking.Pipe.Scalar.Repaint
import FastLDMI.MM.Core

/-! A mask image under a non-injective table. The loop writes into fresh private storage, initialized to false. An insertion sets precisely one bit. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

open MM (Result)
variable {D E : Type} {n : ℕ} {f : D → E}

def invoke (p : Micro.Code K n f) (x : D) : Result E := ⟨f x,p.time x⟩

@[simp] theorem invoke_value (p : Code K n f) (x : D) :
    (invoke p x).value = f x := rfl
theorem invoke_time (p : Code K n f) (x : D) :
    (invoke p x).cost ≤ n := p.bounded x

/-- A scan pays loop control, index read, mask test, branch, and on a hit
a key read and one bit write. -/
def scatter (φ : I → I) (U : Finset I) (Z : Finset I) :
    List I → Result (Finset I)
  | [] => ⟨Z,1⟩
  | i::xs =>
    let r := scatter φ U Z xs
    if i ∈ U then ⟨insert (φ i) r.value,r.cost + 1+1+1+1+1+1⟩
    else ⟨r.value,r.cost + 1+1+1+1⟩

theorem scatter_time {Z : Finset I} {xs : List I} :
    (scatter φ U Z xs).cost ≤ 1 + 6*xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons i xs ih =>
    rw [scatter,List.length_cons]
    split <;> dsimp only <;> omega

theorem scatter_value {Z : Finset I} {xs : List I} :
    (scatter φ U Z xs).value = Z ∪ (xs.toFinset ∩ U).image φ := by
  induction xs with
  | nil => simp [scatter]
  | cons i xs ih =>
    rw [scatter,List.toFinset_cons]
    split
    next h =>
      have p : insert i xs.toFinset ∩ U = insert i (xs.toFinset ∩ U) := by
        ext;simp;grind
      simp [ih,p]
    next h =>
      have p : insert i xs.toFinset ∩ U = xs.toFinset ∩ U := by
        ext;simp;grind
      simp [ih,p]

variable [Fintype I]

def clearCode (K : Type) [Field K] [DecidableEq K] (d : Axis I) :
    Code K (4+d.len*5) (fun _ : Unit => (∅ : Finset I)) := by
  refine Code.asFunction (Code.mask d (.atom (.flag false))) ?_
  intro x;simp

def imageLoop (K : Type) [Field K] [DecidableEq K] (d : Axis I) (φ : I → I) (U : Finset I) :=
  let z := invoke (clearCode K d) ()
  let r := scatter φ U z.value d.indices
  Result.mk r.value (z.cost+1+r.cost)

@[simp] theorem imageLoop_value :
    (imageLoop K o.axis φ U).value = U.image φ := by
  have h : o.axis.indices.toFinset ∩ U = U :=
    inter_eq_right.mpr fun i _ => List.mem_toFinset.mpr (o.axis.contains i)
  simp [imageLoop,scatter_value,h]

theorem imageLoop_time (d : Axis I) :
    (imageLoop K d φ U).cost ≤ 6+11*d.len := by
  unfold imageLoop
  dsimp only
  have h := invoke_time (clearCode K d) ()
  have t := scatter_time (φ:=φ) (U:=U) (Z:=(invoke (clearCode K d) ()).value)
    (xs:=d.indices)
  unfold Axis.len at *
  omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
