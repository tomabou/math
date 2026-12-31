import Rank2.OnlineBool.Simulation

/-! Exact accounting for the reference initialization. -/
set_option autoImplicit false
namespace Rank2.OnlineBool
open Internal Internal.Finite Internal.BoolMM Run
variable {K L : Type} [Field K] [DecidableEq K] [Field L] [DecidableEq L] [Fintype L]
    {m p : ℕ} {A : Wire}

theorem load_stat (L : Type) [Field L] [DecidableEq L] [Fintype L]
    (h : K → ℕ) (x : A K) :
    (load L).run h x = ⟨bank L K,price (Fintype.card L),0⟩ := by
  simp [load,bank,Code.run,Run.bind,Run.pure,Run.step,Run.tab,price]

theorem execute_stat (p : ℕ) [Fact p.Prime] (h : K → ℕ) (q : Product m)
    (x : request m K) :
    let r := (execute p q).run h x
    let u := q.run (height (none : Gauge (ZMod p))) x
    r.val = u.val ∧ price p+u.work ≤ r.work ∧ r.peak = 0 := by
  have hx := recovers h q (L:=ZMod p) x
  obtain ⟨hw,hp⟩ := compile_budget h q (L:=ZMod p) x
  have hl := load_stat (ZMod p) h x
  rw [ZMod.card] at hl
  simp only [execute,Code.run,bind_val,bind_work,bind_peak,hl,Run.pure,
    add_zero,Nat.max_zero,Nat.zero_max]
  exact ⟨hx,Nat.add_le_add_left hw _,hp⟩

theorem price_low (p : ℕ) : p^2+1 ≤ price p := by
  unfold price
  nlinarith

end Rank2.OnlineBool

