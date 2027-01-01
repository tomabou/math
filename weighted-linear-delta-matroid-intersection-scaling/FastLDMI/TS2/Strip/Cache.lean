import FastLDMI.TS2.Strip.Action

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


structure Cache (V K : Type) where
  a : K
  b : K
  c : K
  d : K
  data : Rope V K

namespace Cache
variable {p : Cache V K}

def encode (a b c d : K) (x : Rope V K) := do
  let a ← ref a
  let b ← ref b
  let c ← ref c
  let d ← ref d
  let v ← ref x
  ref (Cache.mk a b c d v)

def base (V K : Type) [Field K] := encode (1:K) 0 0 1 ([] : Rope V K)

def put (p : Cache V K) (x : Rope V K) := do
  let a ← ref p.a
  let b ← ref p.b
  let c ← ref p.c
  let d ← ref p.d
  let y ← ref p.data
  paste a b c d x y

def value (p : Cache V K) (x : Rope V K) := (put p x).val

theorem put_time (p : Cache V K) (x : Rope V K) :
    (put p x).time ≤ 13 + x.length*56 := by
  simp only [put,bind_time,ref_val,ref_time]
  have := paste_time p.a p.b p.c p.d x p.data
  omega

theorem len (p : Cache V K) (x : Rope V K) :
    (p.value x).length = x.length+p.data.length :=
  Strip.length _ _ _ _ _ _

theorem nil (p : Cache V K) (x : Rope V K) :
    p.value x = [] ↔ x = [] ∧ p.data = [] := by
  rw [← List.length_eq_zero_iff,len,Nat.add_eq_zero_iff,List.length_eq_zero_iff,
    List.length_eq_zero_iff]

theorem first (p : Cache V K) (x : Rope V K) :
    one (p.value x) = p.a • one x + p.b • two x + one p.data :=
  Strip.left _ _ _ _ _ _

theorem second (p : Cache V K) (x : Rope V K) :
    two (p.value x) = p.c • one x + p.d • two x + two p.data :=
  Strip.right _ _ _ _ _ _

theorem base_val (x : Rope V K) : (base V K).val.value x = x := by
  induction x with
  | nil => rfl
  | cons r x ih =>
    change (paste 1 0 0 1 (r::x) []).val = _
    rw [paste_cons]
    change (paste 1 0 0 1 x []).val = x at ih
    simp [ih]
end Cache

end Strip

end
end FastLDMI.TS2
