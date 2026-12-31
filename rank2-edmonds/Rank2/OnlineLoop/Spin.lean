import Rank2.OnlineLoop.Round

/-! The only recursive evaluator in the epoch wrapper. A recursive
call receives the successor's physical state, and only occurs under
the continuation passed to the body of one iteration. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace Rank2.OnlineLoop
open Online Forest Forest.Epoch Forest.Epoch.Loop UniformForest UniformForest.Interior
open OnlinePhase
variable {d m n p c t q v w b k : ℕ} {f : Rates} {T : Assets f d m p} {j : Design m n p}

variable {u : ℕ}

@[macro_inline] def advance (a : OnlineStart.Enter)
    (r : Pass T j v w) (hv : 100000000 ≤ v)
    (next : Tail d n m p) (h : Next next v b) :
    Next (Loop.round T j next) v (unitPrice m w+b) :=
  Guard.call
    (P:=fun t => Next t v b → Next (Loop.round T j t) v (unitPrice m w+b))
    (fun N g => roundStep (N:=N) a r g hv) next h

theorem adjust (hu : u = unitPrice m w) (k : ℕ) :
    unitPrice m w + (k*u+1) ≤ (k+1)*u+1 := by
  rw [Nat.succ_mul,←hu]
  omega

@[noinline,nospecialize] def spin (f : Guard Rates) (T : Guard (Assets f.spec d m p))
    (j : Guard (Design m n p)) (a : OnlineStart.Enter)
    (W : Guard ℕ) (r : Pass T.spec j.spec v W.spec) (hv : 100000000 ≤ v)
    (u : ℕ) (hu : u = unitPrice m W.spec) :
    (k : ℕ) → Next (Loop.run T.spec j.spec k) v (k*u+1)
  | 0 => fun z => FF'.fail.pad (by omega)
  | k+1 => fun z =>
    let h := advance (b:=k*u+1) a r hv (Loop.run T.spec j.spec k)
      (fun y => spin f T j a W r hv u hu k y)
    (h z).pad (adjust hu k)
termination_by structural k => k

end Rank2.OnlineLoop
