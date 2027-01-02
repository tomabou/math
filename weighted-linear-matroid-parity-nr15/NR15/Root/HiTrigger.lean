import NR15.Root.HiOperate
import NR15.Root.HiCapsule
import NR15.Root.HiBudget
import NR15.Root.HiSignalCost

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

open NR15.Flag.Aux
variable {F : Type} [Field F] [DecidableEq F] {H : Kit F}
    {v w : Body F} {t : Stage F} {I X D Y : Type} {δ : ℝ} {b c k l : ℕ}

namespace Glide
structure Trigger (H : Kit F) (c : ℕ) extends Signal F c where
  s : H.X
  live : H.invariant (size v.t) v.d s

namespace Trigger
variable (u : Trigger H c)
def cell : Cell H := ⟨u.v,u.s⟩
def first := quick u.t u.x
def cap := limit u.t u.x
theorem well : u.cell.Stable c := ⟨u.valid,u.live⟩
def pool (δ : ℝ) (l : ℕ) : ℝ :=
  if u.first then Epoch.rate δ l (size u.t) else Epoch.reserve δ l (size u.t)
end Trigger

structure Ended (u : Trigger H c) (w : Cell H) (δ : ℝ) (k l : ℕ) (T : ℝ) : Prop where
  change : Advances u.toSignal w.body
  keep : w.Stable c
  room : u.pool δ l ≤ T
  credit : T + w.credit δ k ≤ u.cell.credit δ k + 4*u.pool δ l


theorem Trigger.enough (u : Trigger H c) (d : 0 ≤ δ) :
    Epoch.rate δ l (size u.t) ≤ u.pool δ l := by
  unfold pool;split
  · exact le_rfl
  exact (sized _).budget d l

theorem Trigger.covers (u : Trigger H c) (d : 0 ≤ δ) :
    1 ≤ u.pool δ l := ((sized _).ample d l).trans (u.enough d)

theorem test {J : Type} (U : J → Trigger H c) (d : 0 < δ) (h : 6 ≤ l) :
    Paid F (fun i => (U i).cell.code)
      (fun i => ((U i).first,(U i).cap)) (fun i => (U i).pool δ l) := by
  have w : ∀ i, fee δ (U i).t (U i).x ≤ (U i).pool δ l := by
    intro i
    refine (fee_le (U i).board d).trans ((action_cost _ d.le h _).trans ?_)
    unfold window Trigger.pool Trigger.first
    split
    · rw [Nat.cast_one,mul_one]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (small_h _))
      (zero_le_one.trans ((sized _).ample d.le _))
  have b : Budget (fun i => (U i).pool δ l) := fun i => (U i).covers d.le
  have a := Paid.input (F:=F) (a:=fun i => (U i).cell.code) (T:=fun i => (U i).pool δ l)
  have f := a.fst.seq ((pay_setup (l:=l) (fun i => (U i).toSignal) d.le).mono
    (fun i => (U i).enough d.le))
  have q := f.fst.fst.seq ((paid_vote _ _).fst.mono w)
  exact q.pair ((q.pair f.fst.fst.fst.fst.fst.fst).thenFixed
    (Fixed.left.branch (.num 1) Fixed.right) b)

end Glide
end NR15.Root.High
