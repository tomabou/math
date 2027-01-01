import FastLDMI.TS2.Strip.Cache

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

def update (p : Cache V K) (y : Rope V K) (a b c d : K) := do
  let A ← ref p.a
  let B ← ref p.b
  let C ← ref p.c
  let D ← ref p.d
  let u ← ref p.data
  let t ← fneg d
  let s ← fneg b
  let z ← combine t c A C
  let w ← combine t c B D
  let e ← ref ([] : Rope V K)
  let v ← paste 0 0 t c u e
  let l ← paste s a 0 0 y v
  encode 0 0 z w l

theorem update_time (p : Cache V K) (y : Rope V K) (a b c d : K) :
    (p.update y a b c d).time ≤ 62+56*(p.data.length+y.length) := by
  have t := paste_time 0 0 (-d) c p.data []
  have u := paste_time (-b) a 0 0 y (paste 0 0 (-d) c p.data []).val
  simp only [update,bind_time,bind_val,ref_time,ref_val,fneg,combine,fmul,fadd,encode]
  omega

theorem update_val (p : Cache V K) (y : Rope V K) (a b c d : K) :
    (p.update y a b c d).val =
      ⟨0,0,-d*p.a+c*p.c,-d*p.b+c*p.d,
        (paste (-b) a 0 0 y (paste 0 0 (-d) c p.data []).val).val⟩ := rfl

theorem size (p : Cache V K) (y : Rope V K) (a b c d : K) :
    (p.update y a b c d).val.data.length = p.data.length+y.length := by
  simp only [update_val,Strip.length,List.length_nil]
  omega

theorem update_first (p : Cache V K) (x y : Rope V K) (a b c d : K) :
    one ((p.update y a b c d).val.value x) = a • two y + -b • one y := by
  simp only [update_val,first,Strip.left,one,zero_smul,zero_add,add_zero,add_comm]

theorem update_second (p : Cache V K) (x y : Rope V K) (a b c d : K) :
    two ((p.update y a b c d).val.value x) =
      c • two (p.value x) + -d • one (p.value x) := by
  simp only [update_val,second,first,Strip.right,two,zero_smul,zero_add,add_zero,
    smul_add,add_smul,smul_smul]
  abel

end Cache

end Strip

end
end FastLDMI.TS2
