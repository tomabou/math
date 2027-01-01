import FastLDMI.Micro.Scalar

/-!
# Explicit augmentation of a tight table
-/
open Matrix Sum Finset LDMI
open scoped Matrix
namespace FastLDMI.Motion.Code
open Polar Star Scan Micro Micro.Code
abbrev Block (V K : Type) := (V → V) × Matrix V V K × Finset V × (V → ℤ)
abbrev Wide (V K : Type) := State (H V) K × (H V → K)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]

def prepare (x : Block V K) := problem x.1 (tight x.2.2.2 x.2.1) x.2.2.1

theorem sum_len (d : Axis V) : (d.sum d).len = d.len + d.len := by
  simp [Axis.len,Axis.indices]

def tightTable (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K (128*(d.len+1)^2) (fun x : Block V K => tight x.2.2.2 x.2.1) := by
  let A := Block V K
  let b := ((input K A).last.first.fst V).fst V
  let q := ((input K A).last.last.last.fst V).fst V
  let i := (right K A V).fst V
  let j := right K (A × V) V
  let m := ((q.atIdx d i).sign.same (q.atIdx d j)).branch (b.entry d d i j) (zero K _)
  let y := (tab d (tab d m)).use .matrix
  refine (y.cap ?_).asFunction ?_
  · simp only [Atom.time]; nlinarith
  intro x
  ext i j
  change (if decide (-x.2.2.2 i = x.2.2.2 j) then x.2.1 i j else (0:K)) = _
  simp [tight,lead_apply]

def widen (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K (256*(d.len+1)^2) (fun x : Matrix V V K => extend x) := by
  let A := Matrix V V K
  let W := H V
  let U := (A × W) × W
  let b := (input K (U × V)).first.first.first.fst V
  let i := (right K U V).fst V
  let j := right K (U × V) V
  let r := ((right K (A × W) W).fst V).cases (b.entry d d i j) (zero K _)
  let m := ((right K A W).fst W).cases r (zero K _)
  let y := (tab (d.sum d) (tab (d.sum d) m)).use .matrix
  refine (y.cap ?_).asFunction ?_
  · simp only [Atom.time,sum_len]; nlinarith
  intro x
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> rfl

def heads (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K (128*(d.len+1)) (fun x : Block V K => head x.1 x.2.2.1) := by
  let A := Block V K
  let b := input K ((A × H V) × V)
  let m := b.first.first.first
  let t := b.first.first.last.last.first
  let i := b.last
  let r := (t.mem d i).branch (i.inr V) ((m.atIdx d i).inl V)
  let y := tab (d.sum d) ((right K A (H V)).cases r (i.inr V))
  refine (y.cap ?_).asFunction ?_
  · simp only [Atom.time,sum_len]; omega
  intro x; ext i
  cases i with
  | inl i =>
    change (if decide (i ∈ x.2.2.1) then inr i else inl (x.1 i)) = _
    simp [head]
  | inr => rfl

def sources (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K (32*(d.len+1)) (fun _ : Block V K => source V K) := by
  let p := tab (d.sum d) ((right K (Block V K) (H V)).cases (zero K _) (one K _))
  refine (p.cap ?_).asFunction ?_
  · rw [sum_len]; omega
  intro _; ext i; cases i <;> rfl

def build (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K (640*(d.len+1)^2) (prepare (V := V) (K := K)) := by
  let m := (tightTable d K).seq (widen d K)
  let r := ((heads d K).pair (m.pair (sources d K))).use .makeData
  exact r.cap (by simp only [Atom.time]; nlinarith)

end FastLDMI.Motion.Code
