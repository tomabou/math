import NR53.InitLabPeriodChosenPath
import NR53.InitLabPeriodDualCharge

/-! One linear gate scan at each new clock. The dimensions after the move are controlled by the same visit bound as the advance. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Front Phys Ordinary UpperFile Wedge Spin Spin.Deferred Recovery.Extract Substitute.Pool
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {Q : I → ℕ} {N u rank H d r m n : ℕ} {δ : ℝ}
namespace Bound
open Restitch
variable {k K N₀ j₀ : ℕ} {e : Stock.Engine F k δ} {X : Type}

theorem Kit.Quota.aspect_after {a : Kit F} (q : Kit.Quota a u N) :
    Front.aspect a.next.sheet.1.1.1.1 ≤ 18*((u:ℝ)^12*N) := by
  have size : Front.aspect (conclude (Branched.start a.depot 1)).1.1.1.1 ≤ a.moveBill := by
    apply le_trans (smaller _)
    rw [conclude,same_trace]
    exact (costs_at_least _).trans (one_price _)
  exact size.trans q.move

theorem paid_arrival (x : I → Kit F) (h : Budget T)
    (g : ∀ i, Front.aspect (x i).sheet.1.1.1.1 ≤ T i) :
    Paid F (fun i => (x i).render) (fun i => arrival (x i).sheet) T := by
  have z := Paid.input (F:=F) (a:=fun i => (x i).render) (T:=T)
  have p := (z.fst.thenFixed Kit.fixed_sheet h).fst.fst
  exact (p.seq ((lit_cost _).mono g)).seq (any_cost _ h g)

variable {u N : I → ℕ}

theorem paid_signal (x : I → Kit F) (g : ∀ i, Kit.Quota (x i) (u i) (N i)) :
    Paid F (fun i => (x i).next.render) (fun i => arrival (x i).next.sheet)
      (fun i => (u i:ℝ)^12*N i) := by
  let T₀ := fun i => 18*((u i:ℝ)^12*N i)
  have h : Budget T₀ := fun i => by dsimp [T₀]; linarith [(g i).pos]
  exact (paid_arrival (fun i => (x i).next) h
    (fun i => (g i).aspect_after)).grow 18 (fun i => by norm_num [T₀])

end Bound

end NR53.Branched.Rescan.Period
