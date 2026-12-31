import Rank2.Forest.Allocation
import Rank2.UniformForest.Fragments
import Rank2.OnlinePack.Path

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineSecant
open Online Online.Ordinal
open Forest Forest.Circuit Forest.Secant
variable {n k m b d c a N w H : ℕ} {I : Type*} {J T K : Type} {A B : Wire}


open UniformForest (Trace Outcome)

variable {V : I → Wire} {view : J → I} {f : Flow A V}

theorem allocated_trace {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}
    {x : A K} {y : UniformForest.Outcome V K}
    (ht : UniformForest.Trace h f x w b y) (m : ℕ) :
    UniformForest.Trace h (Flow.after (allocate m) f) x (3*(m+1)+w) b y := by
  have hs : UniformForest.Trace h f (((allocate m : Code A A).run h x).val) w b y := by
    rw [allocated];exact ht
  have he := UniformForest.Trace.after (a:=x) (allocate m) hs
  rw [allocated] at he
  simpa only [Nat.zero_max] using he

theorem allocation (p : Credit N c a w b) (hc : c ≤ d) (ha : a ≤ d*(m+1)) :
    Credit N d 0 (3*(m+1)+w) b := by
  refine p.extend ?_ (by omega)
  rw [Nat.mul_add,Nat.add_zero]
  have := Nat.mul_le_mul_right w hc
  have := Nat.mul_le_mul_left d (show m+1 ≤ 3*(m+1) by omega)
  omega

/-- The already charged per-node structural operations fit in the linear
scratch space allowance. All scalar computations retain their own price. -/
@[macro_inline] def allot (e : FF' f view c a)
    (hc : c ≤ d) (ha : a ≤ d*(m+1)) :
    FF' (Flow.after (allocate m) f) view d 0 where
  run := e.run
  ok := by
    intro K _ _ N h x y hx
    cases e.ok h hx with
    | fail hv ht hw => exact .fail hv (allocated_trace ht m) (allocation hw hc ha)
    | send hv ht hr hw =>
      exact .send hv (allocated_trace ht m) (hr.mono (by omega)) (allocation hw hc ha)
  same := e.same

end Rank2.OnlineSecant

