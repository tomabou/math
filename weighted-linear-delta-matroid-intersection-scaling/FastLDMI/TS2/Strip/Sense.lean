import FastLDMI.TS2.Strip.Update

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


namespace Cache
variable {p : Cache V K} {r : K × K}

def sense (p : Cache V K) (g : V → K) (r : K × K) := do
  let a ← ref p.a
  let b ← ref p.b
  let c ← ref p.c
  let d ← ref p.d
  let t ← ref p.data
  let x ← Pulse.fst r
  let y ← Pulse.snd r
  let s ← dot g t
  let z ← Pulse.fst s
  let w ← Pulse.snd s
  let u ← combine a b x y
  let v ← combine c d x y
  let e ← fadd u z
  let l ← fadd v w
  Pulse.join e l

def Reads (x : Rope V K) (g : V → K) (r : K × K) :=
  r = (g ⬝ᵥ one x,g ⬝ᵥ two x)

theorem sense_val (p : Cache V K) (e : Reads x g r) :
    (p.sense g r).val = (g ⬝ᵥ one (p.value x),g ⬝ᵥ two (p.value x)) := by
  rw [e]
  simp [sense,dot_val,Pulse.fst,Pulse.snd,combine,fmul,fadd,Pulse.join,first,second,
    dotProduct_add,dotProduct_smul]

theorem sense_time (p : Cache V K) (g : V → K) (r : K × K) :
    (p.sense g r).time ≤ 67 + p.data.length*62 := by
  simp only [sense,bind_time,bind_val,ref_time,ref_val,Pulse.fst,Pulse.snd,
    fadd,combine,fmul,Pulse.join]
  have h := dot_time g p.data
  omega

def mix (p : Cache V K) (f g : V → K) (r : K × K) (y : Rope V K) := do
  let t ← dot f y
  let a ← Pulse.fst t
  let b ← Pulse.snd t
  let u ← sense p g r
  let c ← Pulse.fst u
  let d ← Pulse.snd u
  p.update y a b c d

theorem mix_time (p : Cache V K) (f g : V → K) (r : K × K) (y : Rope V K) :
    (p.mix f g r y).time ≤ 160+120*(p.data.length+y.length) := by
  simp only [mix,bind_time,Pulse.fst,Pulse.snd]
  have h := sense_time p g r
  have b := dot_time f y
  have t := update_time p y (dot f y).val.1 (dot f y).val.2
    (sense p g r).val.1 (sense p g r).val.2
  omega

theorem mix_val (p : Cache V K) (f : V → K) (e : Reads x g r) (y : Rope V K) :
    let q := (p.mix f g r y).val
    one (q.value x) = wedge f (one y) (two y) ∧
    two (q.value x) = wedge g (one (p.value x)) (two (p.value x)) ∧
    q.data.length = p.data.length+y.length := by
  have z : (p.mix f g r y).val = (p.update y (f ⬝ᵥ one y) (f ⬝ᵥ two y)
      (g ⬝ᵥ one (p.value x)) (g ⬝ᵥ two (p.value x))).val := by
    have eq : (p.mix f g r y).val = (p.update y (dot f y).val.1 (dot f y).val.2
        (p.sense g r).val.1 (p.sense g r).val.2).val := rfl
    rw [eq,dot_val,sense_val p e]
  rw [z]
  exact ⟨update_first p x y (f ⬝ᵥ one y) (f ⬝ᵥ two y)
      (g ⬝ᵥ one (p.value x)) (g ⬝ᵥ two (p.value x)),
    update_second p x y (f ⬝ᵥ one y) (f ⬝ᵥ two y)
      (g ⬝ᵥ one (p.value x)) (g ⬝ᵥ two (p.value x)),
    size p y (f ⬝ᵥ one y) (f ⬝ᵥ two y)
      (g ⬝ᵥ one (p.value x)) (g ⬝ᵥ two (p.value x))⟩

end Cache

end Strip

end
end FastLDMI.TS2
