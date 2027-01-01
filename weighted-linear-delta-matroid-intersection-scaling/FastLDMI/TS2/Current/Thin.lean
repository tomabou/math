import FastLDMI.TS2.Gauge.Detect

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Current

open Pulse (ref read fmul fsub tab tab_val tab_le bind_val bind_time ref_val ref_time
  test test_val test_time equal)
open Unroll
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {v : Axis V} {P : Input V K} {r f : V → K} {k : ℕ}
    {x y : Stripe V K} {D : Finset V} {s : Fin k → Event V K}
    {o : Event V K} {L M : Matrix V V K} {h : V}

theorem fan_pull (b : f h = 1) (r : V → K) :
    Gauge.pull (fan h f) r = fun i => if i = h then r h else r i - r h * f i := by
  let z := r - r h • f
  have y : z h = 0 := by simp [z,b]
  have w : (z + r h • Star.unitVec K h) ᵥ* fan h f = r := by
    rw [←mulVec_transpose,mulVec_add,fan_fix y,mulVec_smul,fan_row]
    exact sub_add_cancel _ _
  calc
    _ = z + r h • Star.unitVec K h := by
      have k := congrArg (· ᵥ* (fan h f)⁻¹) w.symm
      dsimp only at k
      rw [vecMul_vecMul,mul_nonsing_inv _ (fan_unit b),vecMul_one] at k
      exact k
    _ = _ := by
      ext i;by_cases a : i = h
      · subst i;simp [y]
      simp [a,z]

theorem stamp (p : Unroll.Step P D x L o y M) : o.row o.hub = 1 := by
  cases p with
  | branch e => simpa [emit,e.fixed] using e.branch.ready.1

def revise (v : Axis V) (h : V) (f r : V → K) (a : K) (i : V) := do
  let b ← equal v i h
  test b (fun _ => ref a) (fun _ => do
    let u ← read r i
    let z ← read f i
    let w ← fmul a z
    fsub u w)

theorem revise_time (v : Axis V) (h : V) (f r : V → K) (a : K) (i : V) :
    (revise v h f r a i).time ≤ 21 := by
  simp only [revise,bind_time,test_time,equal,Pulse.read,fmul,fsub,ref_time]
  split <;> decide

def touch (v : Axis V) (s : Fin k → Event V K) (i : Fin k) (r : V → K) := do
  let o ← read s i
  let h ← ref o.hub
  let f ← ref o.row
  let a ← read r h
  tab v (revise v h f r a)

theorem touch_val (p : Unroll.Path P D s) (v : Axis V) (i : Fin k) (r : V → K) :
    (touch v s i r).val = Gauge.pull (fan (s i).hub (s i).row) r := by
  rw [fan_pull (stamp (p.step i))]
  simp [touch,Pulse.read,tab_val,revise,equal,test_val,fmul,fsub]

theorem touch_time (v : Axis V) (s : Fin k → Event V K) (i : Fin k) (r : V → K) :
    (touch v s i r).time ≤ 16 + v.len*25 := by
  simp only [touch,bind_time,bind_val,Pulse.read,ref_time,ref_val]
  have := tab_le v (revise_time v (s i).hub (s i).row r (r (s i).hub))
  omega

end Current

end
end FastLDMI.TS2
