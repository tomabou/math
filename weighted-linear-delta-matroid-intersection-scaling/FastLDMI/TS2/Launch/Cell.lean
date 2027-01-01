import FastLDMI.TS2.Launch.Input

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Launch

open Recursive Activation Gauge Current
variable {m : ℕ} {K : Type} [Field K]
    {L M R : Matrix (Space m) (Space m) K} {B G Q : PairTable m K}
    {S : Chart (Nodes m) (Fin m) K} {α g : Labels m → K} {d : Axis (Space m)}
    {x y z : Store (Space m) K} {l u : ℤ}

open Pulse (ref read test tab fill test_val test_time tab_val tab_le fill_val fill_time
  cell equal fadd fsub fmul intAdd bind_time bind_val ref_val ref_time)

def level (d : Axis (Space m)) (p : Space m → Space m) (q : Space m → ℤ) (l : ℤ)
    (i : Space m) := do
  let j ← read p i
  let t ← equal d j i
  test t (fun _ => ref l) (fun _ => read q i)

def gate (d : Axis (Space m)) (p : Space m → Space m) (M : Matrix (Space m) (Space m) K)
    (i j : Space m) := do
  let k ← read p i
  let h ← read p j
  let a ← equal d k i
  let b ← equal d h j
  test a (fun _ => ref 0) (fun _ =>
    test b (fun _ => ref 0) (fun _ => cell M i j))

def flag (K : Type) [Field K] (d : Axis (Space m)) (h i : Space m) := do
  let a ← equal d i h
  test a (fun _ => ref (1:K)) (fun _ => ref 0)

def emit (d : Axis (Space m)) (p : Space m → Space m) (M : Matrix (Space m) (Space m) K)
    (h : Space m) (r : Space m → K) (i j : Space m) := do
  let a ← gate d p M i j
  let b ← flag K d h i
  let c ← flag K d h j
  let x ← read r i
  let y ← read r j
  let e ← fmul b y
  let g ← fmul x c
  let z ← fsub e g
  fadd a z

theorem level_val (d : Axis (Space m)) (q : Space m → ℤ) (l : ℤ) (i : Space m) :
    (level d mate q l i).val = reset q l i := by
  simp [level,Pulse.read,equal,test_val,reset]

theorem gate_val (d : Axis (Space m)) (M : Matrix (Space m) (Space m) K)
    (i j : Space m) : (gate d mate M i j).val = cut M i j := by
  by_cases e : mate i = i
  · simp [gate,Pulse.read,equal,test_val,cut,e]
  simp [gate,Pulse.read,equal,test_val,cut,e,cell]

theorem flag_val (d : Axis (Space m)) (h i : Space m) :
    (flag K d h i).val = Star.unitVec K h i := by
  simp [flag,equal,test_val,Star.unitVec,Pi.single_apply]

theorem emit_val (d : Axis (Space m)) (M : Matrix (Space m) (Space m) K)
    (h : Space m) (r : Space m → K) (i j : Space m) :
    (emit d mate M h r i j).val = (cut M + Gauge.spoke h r) i j := by
  simp [emit,gate_val,flag_val,Pulse.read,fadd,fmul,fsub,Gauge.spoke,vecMulVec_apply]

end Launch

end
end FastLDMI.TS2
