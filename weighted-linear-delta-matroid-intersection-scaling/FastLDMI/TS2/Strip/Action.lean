import FastLDMI.TS2.Strip.Pair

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

variable {x y z : Rope V K}


def combine (a b c d : K) := do
  let e ← fmul a c
  let f ← fmul b d
  fadd e f

def transformed (a b c d : K) (r : Cell V K) := do
  let i ← Pulse.fst r
  let z ← Pulse.snd r
  let x ← Pulse.fst z
  let y ← Pulse.snd z
  let x' ← combine a b x y
  let y' ← combine c d x y
  let z' ← Pulse.join x' y'
  Pulse.join i z'

def paste (a b c d : K) (x y : Rope V K) :=
  roll x (transformed a b c d) y cons

theorem paste_time (a b c d : K) (x y : Rope V K) :
    (paste a b c d x y).time ≤ 3 + x.length*56 := by
  exact roll_le (n:=45) (m:=5) x y cons (fun _ => le_rfl) (fun _ _ => le_rfl)

theorem paste_cons (a b c d : K) (r : Cell V K) (x y : Rope V K) :
    (paste a b c d (r::x) y).val =
      (r.1,a*r.2.1+b*r.2.2,c*r.2.1+d*r.2.2)::(paste a b c d x y).val := rfl

theorem paste_vals (a b c d : K) (x y : Rope V K) :
    one (paste a b c d x y).val = a • one x + b • two x + one y ∧
    two (paste a b c d x y).val = c • one x + d • two x + two y ∧
    (paste a b c d x y).val.length = x.length + y.length := by
  induction x with
  | nil =>
    rw [show (paste a b c d [] y).val = y from rfl]
    simp [one,two]
  | cons r x ih =>
    simp only [paste_cons,one,two,ih.1,ih.2.1,List.length_cons,ih.2.2]
    simp only [add_smul,smul_add,smul_smul]
    exact ⟨by abel,by abel,by omega⟩

theorem left (a b c d : K) (x y : Rope V K) :
    one (paste a b c d x y).val = a • one x + b • two x + one y := (paste_vals ..).1

theorem right (a b c d : K) (x y : Rope V K) :
    two (paste a b c d x y).val = c • one x + d • two x + two y := (paste_vals ..).2.1

theorem length (a b c d : K) (x y : Rope V K) :
    (paste a b c d x y).val.length = x.length + y.length := (paste_vals ..).2.2

end Strip

end
end FastLDMI.TS2
