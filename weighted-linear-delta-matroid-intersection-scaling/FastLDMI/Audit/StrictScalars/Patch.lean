import FastLDMI.Audit.StrictScalars.Primitive
import FastLDMI.DTree.Buffer

/-! # Installing one pending pivot on either enumeration
The two gathered columns, the stack read and the guarded reciprocal
are evaluated before either mask cell is changed. -/

namespace FastLDMI.Audit.StrictScalars.Patch
open LDMI Arms.Finish
open MM (Result)
open Gliding.Columns (divide divide_eq)
noncomputable section

variable {V K : Type} [DecidableEq V] [Field K] {z : K → Bool}

inductive Step (V : Type) where
  | load | index (i : V) | mark (i : V) | saveField | consHead | consTail | add | call | ret

def finish (z : K → Bool) (P : Pack V K) (x y : V)
    (f t : Result (V → K)) : Result (Pack V K) :=
  let s := entry P.base x y P.patches
  let q := divide z 1 s.value
  let ops : List (Step V) := [.load,.index x,.call,.load,.index y,.call,
    .load,.index x,.index y,.load,.call,.saveField,.saveField,.saveField,
    .load,.mark y,.mark x,.consHead,.consTail,.load,.add,.saveField,
    .saveField,.saveField,.saveField,.ret]
  let p : Arms.Finish.Patch V K := ⟨f.value,t.value,q.value⟩
  ⟨⟨P.base,insert x (insert y P.mask),p :: P.patches,P.count+1⟩,
    f.cost+t.cost+s.cost+(ops.length+q.cost)⟩

def push (z : K → Bool) (d : Axis V) (P : Pack V K) (x y : V) :=
  finish z P x y (Pack.gather d P x) (Pack.gather d P y)

def extend (z : K → Bool) (d : DTree.Index V) (P : Pack V K) (x y : V) :=
  finish z P x y (DTree.Buffer.gather d P x) (DTree.Buffer.gather d P y)

theorem push_eq (h : ZeroOracle z) (d : Axis V) (P : Pack V K) (x y : V) :
    push z d P x y = Pack.push d P x y := by
  simp only [push,finish,Pack.push,divide_eq h,one_div]
  rfl

theorem extend_eq (h : ZeroOracle z) (d : DTree.Index V) (P : Pack V K) (x y : V) :
    extend z d P x y = DTree.Buffer.push d P x y := by
  simp only [extend,finish,DTree.Buffer.push,divide_eq h,one_div]
  rfl

omit [Field K] in
theorem mask_bit (P : Pack V K) (x y i : V) :
    (i ∈ insert x (insert y P.mask)) ↔ i = x ∨ i = y ∨ i ∈ P.mask := by simp

theorem pivot_eq (h : ZeroOracle z) (d : DTree.Index V) (P : Pack V K) (x y : V) :
    (extend z d P x y).value.current = LDMI.pivot P.current x y := by
  rw [extend_eq h,DTree.Buffer.current_push]

end
end FastLDMI.Audit.StrictScalars.Patch
