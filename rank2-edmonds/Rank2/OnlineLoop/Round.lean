import Rank2.OnlineLoop.CheckIn

/-! Dispatch a live lane directly to the pass routine. On a reset,
first rebuild the lanes or report the already constructed witness. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace Rank2.OnlineLoop
open Online Forest Forest.Epoch Forest.Epoch.Loop UniformForest UniformForest.Interior
open OnlinePhase
variable {d m n p c t q v w b k : ℕ} {f : Rates} {T : Assets f d m p} {j : Design m n p}

open Exterior
variable {N : Guard (Tail d n m p)}

@[macro_inline] def greet (a : OnlineStart.Enter)
    (r : Pass T j v w) (h : Next N.spec v b) (hv : 100000000 ≤ v) (y : BerthData m p) :
    FF' (Loop.welcome y.view T j N.spec) (Option.map State.model)
      v (OnlineStart.budget m+(w+b+200000*(m+1)+2)+1) := by
  unfold Loop.welcome
  apply FF'.bind ((a d m n p T.hd y).mono hv le_rfl)
  intro u
  cases u with
  | none =>
    exact (FF'.send (V:=End (m:=m) (p:=p) n) (view:=Option.map State.model)
      none (c:=v) EC.arg).pad (by omega)
  | some u =>
    exact (resetPass (N:=N) r h y u).pad (b:=w+b+200000*(m+1)+2) (Nat.le_succ _)

def unitPrice (m w : ℕ) := 100201000*per m+w

theorem enter_le (m : ℕ) : OnlineStart.budget m ≤ 100000000*per m := by
  unfold OnlineStart.budget
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (per_pow m (k:=3) (by decide))

/-- A fixed charge covers dispatch and passing the continuation
pointer. The initial resident headers are charged separately. -/
@[macro_inline] def tick {A : Wire} {I : Type 1} {V : I → Wire} {α : Type} {view : α → I}
    {u : Flow A V} (f : FF' u view v b) : FF' u view v (b+128+1) :=
  FF'.charge (.step () 128) ⟨le_rfl,rfl⟩ f

theorem resetBound (m w b : ℕ) :
    OnlineStart.budget m + (w+b+200000*(m+1)+2) + 1 + 128 + 1 ≤ unitPrice m w + b := by
  unfold unitPrice
  have := enter_le m
  have := per_pos m
  omega

theorem readyBound (m w b : ℕ) :
    w+b+128+1 ≤ unitPrice m w + b := by
  unfold unitPrice
  have := per_pos m
  omega

@[macro_inline] def roundStep (a : OnlineStart.Enter)
    (r : Pass T j v w) (h : Next N.spec v b) (hv : 100000000 ≤ v) :
    Next (Loop.round T j N.spec) v (unitPrice m w + b) := by
  intro z
  cases z with
  | inl y =>
    exact (tick (greet (N:=N) a r h hv y)).pad (resetBound m w b)
  | inr y =>
    exact (tick (r N b h y)).pad (readyBound m w b)

end Rank2.OnlineLoop
