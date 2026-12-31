import Rank2.OnlineLoop.Prices
import Rank2.OnlineLoop.Spin
import Rank2.UniformForest.Landing

/-! Initial rebuilding and the actual dynamic call to the orbit. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace Rank2.OnlineLoop
open Online Forest Forest.Epoch Forest.Epoch.Loop UniformForest UniformForest.Interior
open OnlinePhase
variable {d m n p c t q v w b k : ℕ} {f : Rates} {T : Assets f d m p} {j : Design m n p}

open Exterior

@[noinline,nospecialize] def beginAt (f : Guard Rates) (T : Guard (Assets f.spec d m p))
    (j : Guard (Design m n p)) (a : OnlineStart.Enter)
    (r : Pass T.spec j.spec v (q*per m)) (hv : 100000000 ≤ v)
    (u : ℕ) (hu : u = unitPrice m (q*per m)) (y : BerthData m p) :
    FF' (Loop.begin T.spec j.spec y.view) (Option.map State.model) v (quota q*reserve m) := by
  let x := turns y
  have h := turns_ok y
  let s := Guard.call
    (P:=fun w => Pass T.spec j.spec v w → u = unitPrice m w →
      Next (Loop.run T.spec j.spec x.val) v (x.val*u+1))
    (fun W r h => spin f T j a W r hv u h x.val)
    (q*per m) r hu (.inl y)
  let t := FF'.charge x (b:=4096*per m) ⟨h.work,rfl⟩ s
  apply FF'.relabel (t.pad (run_paid hu (turns_le y)))
  unfold Loop.begin x
  rw [h.val]
  rfl

def initEC (d m n p : ℕ) : EC (Loop.init d m n p) 2048 128 := by
  unfold Loop.init
  emit_ec

def selectEC (d m n p : ℕ) : EC (Loop.select d m n p) 2048 128 := by
  unfold Loop.select
  emit_ec

@[macro_inline] def fresh (a : OnlineAssets.Program T c t) (z : State m p) :
    FF' (Rebuild.boundary T.wake (Journal.empty z.model)) BerthData.view
      4128 (berthExtra m+(12*m+24)+1) :=
  (Exterior.launch d a.min z.saved.ok z.coded).relabel (by rw [a.wake];rfl)

theorem opening_cost (m n : ℕ) :
    1+(128+(berthExtra m+(12*m+24)+1)+1)+2+(128+n+1)+1 ≤ n+5000*(m+1) := by
  have h := berthExtra_le m
  omega

@[noinline,nospecialize] def opening (f : Guard Rates) (T : Guard (Assets f.spec d m p))
    (j : Guard (Design m n p)) (a : OnlineStart.Enter)
    (r : Pass T.spec j.spec v (q*per m)) (hv : 100000000 ≤ v)
    (u : ℕ) (hu : u = unitPrice m (q*per m)) (e : OnlineAssets.Program T.spec c t)
    (z : State m p) :
    FF' (Loop.openFirst z.model T.spec j.spec) (Option.map State.model)
      v (quota q*reserve m + 5000*(m+1)) := by
  have h₁ : 2048 ≤ v := le_trans (by decide) hv
  have h₂ : 4128 ≤ v := le_trans (by decide) hv
  unfold Loop.openFirst
  apply FF'.pad _ (opening_cost m _)
  apply FF'.bind (FF'.after ((initEC d m n p).mono h₁ le_rfl)
    ((fresh e z).mono h₂ le_rfl)).retain
  exact fun y => FF'.after ((selectEC d m n p).mono h₁ le_rfl)
    (beginAt f T j a r hv u hu y)

end Rank2.OnlineLoop
