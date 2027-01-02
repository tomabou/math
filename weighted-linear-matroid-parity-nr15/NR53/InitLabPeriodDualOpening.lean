import NR53.InitLabPeriodDualCharge

/-! The same runtime record is constructed on first entering a period. Fresh stack reads need only a prefix controlled by the period length. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Front Phys Restitch Ordinary Recovery.Extract Substitute.Pool
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {m n H N d D t rank : ℕ}
  {y : Cabinet F} {z : Depot F} {b : Addr}
namespace Bound

namespace Kit

structure Ready (a : Kit F) (D N : ℕ) : Prop where
  room : 1 ≤ N
  width : a.sheet.1.1.1.1.1.1 ≤ N
  stop : a.stock.1.1.1 ≤ N
  depth : ∀ i < a.stock.1.1.1, a.stock.virtual i = true →
    (a.sheet.2 i).2.1 ≤ 6*(D+1)

variable {a : Kit F} (k : Ready a D N)
include k

theorem Ready.start : 1 ≤ ((D:ℝ)+1)*N :=
  one_le_mul_of_one_le_of_one_le (by simp) (Nat.one_le_cast.mpr k.room)

theorem Ready.axes : (a.sheet.1.1.1.1.1.1:ℝ) ≤ ((D:ℝ)+1)*N :=
  (Nat.cast_le.mpr k.width).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by simp))

theorem Ready.strip :
    (a.stock.1.1.1:ℝ)*((6*(D+1)+1:ℕ):ℝ) ≤ 7*(((D:ℝ)+1)*N) := by
  push_cast
  calc
    _ ≤ (N:ℝ)*(7*((D:ℝ)+1)) :=
      mul_le_mul (Nat.cast_le.mpr k.stop) (by linarith [(Nat.cast_nonneg (α:=ℝ) D)])
        (by positivity) (by positivity)
    _ = _ := by ring

omit k in
theorem opening {D N : ι → ℕ} (a : ι → Kit F)
    (e : ∀ i, Ready (a i) (D i) (N i)) :
    Paid F (box ∘ a) (render ∘ a) (fun i => ((D i:ℝ)+1)*N i) := by
  let T := fun i => 7*(((D i:ℝ)+1)*N i)
  have h : Budget T := fun i => by dsimp [T]; linarith [(e i).start]
  have r := paid_render a (fun i => 6*(D i+1)) h
    (fun i => by dsimp [T]; linarith [(e i).axes,(e i).start])
    (fun i => (e i).depth) (fun i => (e i).strip)
  exact r.grow 7 (by intro i; norm_num [T])

end Kit
end Bound

end NR53.Branched.Rescan.Period
