import FastLDMI.Maintain.Code.Prepare
import FastLDMI.Maintain.Finish

/-! # Scalar implementation of snapshot access -/
open Matrix Finset LDMI
open scoped Matrix Classical
namespace FastLDMI.Arbor.Code
open Polar Motion Micro Micro.Code
noncomputable section
variable {V K : Type} [Field K] [DecidableEq K] [DecidableEq V] [Fintype V]

abbrev Saved (V K : Type) := Store V K × (V → K)

def readPacket (V K : Type) [Field K] [DecidableEq K] :
    Micro.Code K 256 (packet (V := V) (K := K)) := by
  let A := Twig V K
  let x := input K A
  let p := right K A (Payload V K)
  let w := (p.last.last.use .makeStore).pair p.last.first
  let y := (p.first.same (small K _ 0 (by decide))).branch (w.use .yes) (.atom .no)
  let t := x.inspect (.atom .no) (.atom .no) y
  refine (t.cap ?_).asFunction ?_
  · simp only [Atom.time]; omega
  intro u
  cases u with
  | point => rfl
  | pair => rfl
  | fork l g b a =>
    change (if decide (l = (↑(0:ℕ) : ℤ)) then some (Store.mk b a,g) else none) = _
    simp [packet]

def find (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K 320 (fun a : Store V K × V => below a.1 a.2) := by
  let s := left K (Store V K) V
  let i := right K (Store V K) V
  exact ((s.twig d i).seq (readPacket V K)).cap (by simp only [Atom.time]; omega)

def scatterAll (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K (512*(d.len+1)) (scatter (V := V) (K := K)) := by
  let A := Store V K × V
  let x := input K A
  let p := right K A (Saved V K)
  let i := x.last.fst (Saved V K)
  let b := (find d K).option (x.first.root d x.last) (p.first.root d i)
  let y := tab d b
  refine (y.cap ?_).asFunction ?_
  · simp only [Atom.time]; omega
  intro z; ext i
  simp only [scatter,id_eq]
  cases below z i <;> rfl

def restoreAll (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K (512*(d.len+1)) (recover (V := V) (K := K)) := by
  let A := Store V K × V
  let x := input K A
  let p := right K A (Saved V K)
  let i := x.last.fst (Saved V K)
  let b := (find d K).option (x.first.node d x.last) (p.first.node d i)
  let y := tab d b
  refine (y.cap ?_).asFunction ?_
  · simp only [Atom.time]; omega
  intro z; funext i
  simp only [recover,id_eq]
  cases below z i <;> rfl

def unwind (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K (512*(d.len+1)) (undo (V := V) (K := K)) := by
  let A := Store V K × V
  let x := input K (Store V K)
  let p := right K A (Saved V K)
  let i := (right K (Store V K) V).fst (Saved V K)
  let k := (p.last.atIdx d i).use .neg
  let mode := tab d (Micro.Code.atom (K := K) (.kind (A := A) .off))
  let row := tab d ((find d K).option (zero K _) k)
  let y := (x.roots.pair (mode.pair row)).use .makePlan
  refine (y.cap ?_).asFunction ?_
  · simp only [Atom.time]; omega
  intro z
  simp only [undo,id_eq]
  congr 1
  funext i
  cases below z i <;> rfl

end
end FastLDMI.Arbor.Code
