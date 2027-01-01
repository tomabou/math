import FastLDMI.TS2.Strip.Sense
import FastLDMI.Pulse.Index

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

def next (p : Cache V K) (f g : V → K) (r : K × K) (x y : Rope V K) := do
  let v ← ref y.isEmpty
  test v (fun _ => ref p) (fun _ => do
    let d ← ref p.data
    let w ← ref x.isEmpty
    let z ← ref d.isEmpty
    let u ← Pulse.both w z
    test u (fun _ => encode 0 0 0 0 y) (fun _ => p.mix f g r y))

theorem next_val (p : Cache V K) (f g : V → K) (r : K × K) (x y : Rope V K) :
    (p.next f g r x y).val = if y = [] then p else if p.value x = [] then
      ⟨0,0,0,0,y⟩ else (p.mix f g r y).val := by
  simp [next,encode,test_val,Pulse.both_val,nil]

theorem next_time (p : Cache V K) (f g : V → K) (r : K × K) (x y : Rope V K) :
    (p.next f g r x y).time ≤ 200+120*(p.data.length+y.length) := by
  have e := mix_time p f g r y
  simp only [next,bind_time,ref_time,bind_val,ref_val,test_time,Pulse.both,encode]
  split
  · omega
  split <;> split <;> omega

theorem next_len (p : Cache V K) (f g : V → K) (r : K × K) (x y : Rope V K) :
    (p.next f g r x y).val.data.length = p.data.length + y.length := by
  rw [next_val]
  split
  · simp_all
  split
  · rename_i n
    simp [(p.nil x).mp n]
  simp only [mix,bind_val,size]

theorem next_join (p : Cache V K) (f g : V → K) (r : K × K) (x y : Rope V K) :
    ((p.next f g r x y).val.value x).length = (p.value x).length + y.length := by
  rw [len,len,next_len,Nat.add_assoc]
end Cache

end Strip

end
end FastLDMI.TS2
