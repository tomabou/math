import NR15.Root.HighMeasure

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical
open NR53.Phys NR53.Phys.Bands NR53.Front NR53.Branched.Rescan.Period
open NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR15.Flag.Aux
variable {F : Type} [Field F] [DecidableEq F]
  {t : Stage F} {x : Digit.Frame F} {j c : ℕ}

theorem span_le (t : Stage F) : Study.span t ≤ total (size t) := by
  apply le_trans _ (wide_total t)
  unfold Study.span wide
  omega

theorem short (a : NR15.Flag.Renew.Fresh x (Study.span t)) :
    Restart.Short (warehouse x) (1 * Rounds.increment (Study.span t)) := by
  rw [one_mul]
  exact fun i _ => (a.short i).trans (Nat.le_add_left _ _)

theorem narrow (a : NR15.Flag.Renew.Fresh x (Study.span t)) :
    logFactor (heightSum (Branched.start (warehouse x) 0)+1) ≤ 8*logFactor (total (size t)) :=
  (Rounds.depth_log (short a) a.span (Study.sup t).2.2.1 le_rfl).trans
    (Nat.mul_le_mul_left _ (logFactor_mono (span_le t)))

namespace Body
variable {v : Body F}

theorem Valid.stored (a : v.Valid c) : Window.Stored (warehouse v.x) v.K := by
  have u := a.point.table
  unfold dep at u
  rwa [v.frame] at u

theorem dim (v : Body F) : v.d.n = Digit.width v.x := by
  have e : Digit.width v.d.x = v.d.n := v.d.q.filed.length
  rw [v.frame] at e
  exact e.symm

theorem depth (a : 4194304 ≤ c) (q : Window.Stored (warehouse v.x) v.K) (j : v.j ≤ maxClock v.t)
    (h : Meter.tall v.scale (16*threshold v.t v.j) v.poles) :
    tall (total (size v.t)) (rank (size v.t)) (radius (size v.t)) (cap c (size v.t))
      v.d.n (world v.d) := by
  have u : Window.Stored (dep v.d) v.K := by unfold dep; rwa [v.frame]
  have p := (profiled v.d u).sound
  have w : world v.d = Branched.start (warehouse v.x) 0 := by unfold world dep; rw [v.frame]
  rw [w,v.dim] at p ⊢
  intro i
  have e : 16*threshold v.t v.j ≤ cap c (size v.t) :=
    by
      rw [Nat.mul_comm,cap]
      apply Nat.mul_le_mul (radius_le v.t j)
      exact Nat.le_trans (by omega : 16 ≤ c+1) (Nat.le_mul_of_pos_right _
        (pow_pos (logFactor_pos _) _))
  exact (count_bound (N:=wide v.t) (R:=high v.t) (L:=(stretch v.t)^2)
    p q.depth (radius_le v.t j) i).trans ((h i).trans e)

theorem ready (a : 4194304 ≤ c) (j : v.j ≤ maxClock v.t) (u : Mast.Clean v.x)
    (f : NR15.Flag.Renew.Fresh v.x (Study.span v.t))
    (o : ∀ t, Window.Preferred (warehouse v.x) v.base t)
    (m : Situated v.t v.x)
    (h : Meter.tall v.scale (16*threshold v.t v.j) v.poles)
    (q : Window.Stored (warehouse v.x) v.K) (canon : Cedar.Canonical (warehouse v.x))
    (distinct : Cedar.Unique (warehouse v.x)) (tips : High.tips v.x) : v.Valid c := by
  have i : Digit.height v.x ≤ 2*v.t.rows := v.marked.stored.rows
  have d : dark v.d = Digit.height v.x := by unfold dark world dep; rw [v.frame];rfl
  have r := high_rank v.t
  have n := span_le v.t
  refine ⟨j,u,f,o,m,h,⟨scaled v.t a,?_,?_,?_,?_,?_,?_,?_,depth a q j h⟩,canon,distinct,tips⟩
  · rw [v.dim]
    exact f.span.trans n
  · rw [d]
    unfold high at r
    omega
  · rw [v.stage]
    unfold Study.span at n
    omega
  · rw [v.stage]
    unfold high at r
    omega
  · unfold dep
    rwa [v.frame]
  · unfold world dep
    rw [v.frame]
    exact narrow f
  · unfold world dep
    rw [v.frame,v.dim]
    exact u

end Body

end NR15.Root.High
