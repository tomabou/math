import Rank2.OnlineLoop.Opening

/-! Assemble the online entry provider from the initial lane builder
and one-step evaluators. Both are independent of the height monitor. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace Rank2.OnlineLoop
open Online Forest Forest.Epoch Forest.Epoch.Loop UniformForest UniformForest.Interior
open OnlinePhase
variable {d m n p c t q v w b k : ℕ} {f : Rates} {T : Assets f d m p} {j : Design m n p}

@[noinline,nospecialize] def provider (a : OnlineStart.Enter) (g : Gives c t q) :
    Provider c t (scale q) := by
  intro d m n p f T j u h z
  let r := prices q m
  have hr := prices_ok q m
  have ht : q*span m ≤ r.val.1 ∧ 100000000 ≤ r.val.1 :=
    hr.val.1.symm ▸ scale_ok q m
  let f₀ := g d m n p f T j u h r.val.1 ht.1
  let y := opening f T j a f₀ ht.2 r.val.2 hr.val.2 u z
  exact (FF'.charge r (b:=144*reserve m) ⟨hr.work,rfl⟩ y).mono hr.val.1.le (scale_room m q)

theorem provided (a : OnlineStart.Enter) (g : Given) : OnlinePhase.Provided := by
  intro c t
  obtain ⟨q,⟨f⟩⟩ := g c t
  exact ⟨scale q,⟨provider a f⟩⟩

end Rank2.OnlineLoop
