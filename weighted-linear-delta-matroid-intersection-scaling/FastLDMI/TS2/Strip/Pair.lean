import FastLDMI.Arms.Twin
import FastLDMI.Pulse.Rule

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Strip

open Pulse (ref read put tab cons roll fmul fadd fsub fneg bind_val bind_time ref_val ref_time
  roll_val roll_le tab_val tab_le test test_val test_time)
open Star (unitVec)
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t D E W : Finset V}
    {f g : V → K} {i j : V} {a b c d : K} {n k : ℕ}

abbrev Cell (V K : Type) := V × K × K
abbrev Rope (V K : Type) := List (Cell V K)
abbrev Bank (I V K : Type) := I → Rope V K

variable {x y : Rope V K}

def one : Rope V K → V → K
  | [] => 0
  | r::x => r.2.1 • unitVec K r.1 + one x

def two : Rope V K → V → K
  | [] => 0
  | r::x => r.2.2 • unitVec K r.1 + two x

def add (x y : K × K) := do
  let a ← Pulse.fst x
  let b ← Pulse.snd x
  let c ← Pulse.fst y
  let d ← Pulse.snd y
  let s ← fadd a c
  let t ← fadd b d
  Pulse.join s t

def readCell (f : V → K) (x : Cell V K) := do
  let i ← Pulse.fst x
  let u ← read f i
  let y ← Pulse.snd x
  let a ← Pulse.fst y
  let b ← Pulse.snd y
  let s ← fmul a u
  let t ← fmul b u
  Pulse.join s t

def dot (f : V → K) (x : Rope V K) := do
  let zero ← Pulse.join (0:K) (0:K)
  roll x (readCell f) zero add

theorem dot_val (f : V → K) (x : Rope V K) :
    (dot f x).val = (f ⬝ᵥ one x, f ⬝ᵥ two x) := by
  simp only [dot,bind_val,roll_val]
  induction x with
  | nil => simp [one,two,Pulse.join]
  | cons z x ih =>
    rw [one,two,List.foldr_cons,ih]
    simp [add,readCell,Pulse.fst,Pulse.snd,Pulse.join,Pulse.read,fmul,fadd,
      dotProduct_add,dotProduct_smul]

theorem dot_time (f : V → K) (x : Rope V K) :
    (dot f x).time ≤ 8+x.length*62 := by
  rw [show 8+x.length*62 = 5+(3+x.length*62) by omega]
  exact Nat.add_le_add_left
    (roll_le (n:=28) (m:=28) x _ add (p:=readCell f)
      (fun _ => by change (28:ℕ) ≤ 28;exact le_rfl)
      (fun _ _ => by change (24:ℕ) ≤ 28;decide)) 5

end Strip

end
end FastLDMI.TS2
