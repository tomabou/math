import NR53.WideLabReleaseInput
import NR53.InitLabPeriodExitAware
import NR53.TieLabMidChallengeResult
import NR53.InitLabPeriodBroadSpace
import NR53.LapwingOuterWeights

/-! Resolve changed marks through the layout of the returned file, including its masked auxiliary columns. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Restore
open Branched Branched.Rescan Branched.Restart Branched.Rescan.Period
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
open Branched.Rescan.Period.Bound
variable {F : Type} [Field F] [DecidableEq F] {n m d o r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J V : Selection p}
  {S : Selection r} {L : Prices r h} {l : Ordinary.Answer}
  {B : Input F} {cap age : ℕ} {old newer : Mem Bool}
  {a : Settings} {N u : ℕ}
  {A₁ : Mat F a.1.1 a.1.2} {w₁ : Fin a.1.2 → ℤ} {L₁ : Prices a.1.1 h}
  {J₁ V₁ : Selection a.1.2} {S₁ : Selection a.1.1}

def released (p : ℕ) (l : Ordinary.Answer) (B : Input F) :=
  ExitFile.state p l B.result.1

theorem Granted.aware (z : Granted A w L J V S l B cap age)
    (chg : ∀ i : Fin p, old i.val ≠ newer i.val → i ∈ V) {U : Selection d} :
    Repair.Actual.Middle.Aware (S:=U) p (released p l B).2.1.1
      (released p l B).2.1.2.2 old newer age cap := by
  obtain ⟨n,τ,α,q,P,E,H,f,_,g⟩ := z.finalFile
  exact ExitFile.aware f (fun i h => ⟨false,g i (chg i h)⟩) (U:=U)

theorem Granted.labels (z : Granted A w L J V S l B cap age) :
    Restart.Oriented J (released p l B).2.1.2.2 (released p l B).2.1.2.1 := z.oriented

theorem Granted.masks (z : Granted A w L J V S l B cap age) :
    Substitute.Pool.chosen p l.1 = J ∧ Substitute.Pool.chosen r l.2 = S := by
  obtain ⟨n,τ,α,q,P,E,H,f,_,_⟩ := z.finalFile
  exact ⟨Finset.ext fun i => Substitute.Pool.chosen_iff.trans (f.mask.pair i),
    Finset.ext fun i => Substitute.Pool.chosen_iff.trans (f.mask.one i)⟩

/-! Keep the same size parameter after release, with an explicit bound on the number of stored nodes. -/
section
open Substitute.Pool Phase

theorem Granted.current (z : Granted A₁ w₁ L₁ J₁ V₁ S₁ l B cap age)
    (f : Feasible A₁ w₁ L₁ J₁ S₁) (small : S₁.card ≤ a.2.1.2)
    (row : 14*B.result.1.1.rows+5 ≤ a.2.1.1^12) :
    Current a A₁ w₁ L₁ (released a.1.2 l B) := by
  obtain ⟨n,τ,α,q,P,E,H,raw,priority,_⟩ := z.finalFile
  exact ExitFile.current raw priority f small row

theorem Granted.bounded (z : Granted A₁ w₁ L₁ J₁ V₁ S₁ l B cap age)
    (f : Feasible A₁ w₁ L₁ J₁ S₁) (small : S₁.card ≤ a.2.1.2)
    (r₁ : Rescan.Room a (released a.1.2 l B) N)
    (log : B.2.2.1.count ≤ 152*N*logFactor N) :
    Rescan.Light (released a.1.2 l B) N ∧ Renew.Feed.DepthFit (released a.1.2 l B) N := by
  let y := B.result.1
  let s := released a.1.2 l B
  have w : Current a A₁ w₁ L₁ s := z.current f small r₁.row
  have c : y.1.count ≤ 152*N*logFactor N := z.count.trans_le log
  refine ⟨((tickets_le s.2.1.1).trans_eq w.full.mass).trans
    ((Restart.count_refresh (Restart.clean y)).trans c),?_⟩
  have h := Broad.many r₁
  have s₀ : y.1.width ≤ N := by
    have b : 13*(y.1.width+1) ≤ N := r₁.span
    omega
  have l : logFactor N ≤ N+2 :=
    (Nat.log_le_self 2 (N+2)).trans (by omega)
  have b : y.1.count ≤ (N+2)^3 := c.trans (by
    rw [pow_succ,sq]
    exact Nat.mul_le_mul (by nlinarith) l)
  have m : Roll.depth (unroll s.2.1.1) ≤ (N)*((N+2)^3) :=
    (Rounds.depth_total (Renew.Feed.short_conversion (Restart.clean y))).trans (Nat.mul_le_mul s₀ b)
  exact Repair.Actual.Observed.log_bound ((Nat.add_le_add_right m 2).trans (by
    nlinarith [Nat.zero_le (N^3),Nat.zero_le (N^2),Nat.zero_le N]))

/-! Bound the resulting row dimension by twice the original rank without using a size promise on the released file. -/
theorem Granted.height_bound (z : Granted A w L J V S l B cap age)
    (g : Feasible A w L J S) : B.result.1.1.rows ≤ 2*r := by
  obtain ⟨n,τ,α,q,P,E,H,raw,prio,_⟩ := z.finalFile
  exact Rescan.Outer.limit_height (z:=released p l B)
    ((ExitFile.rebuilt raw).attach_full (ExitFile.priority raw prio)) z.labels g.basis

theorem Granted.space (z : Granted A₁ w₁ L₁ J₁ V₁ S₁ l B cap age)
    (f : Feasible A₁ w₁ L₁ J₁ S₁)
    (slack : 28*a.1.1+5 ≤ a.2.1.1^12) (scale : a.2.1.1^12 ≤ N)
    (span : 13*(B.2.2.1.width+1) ≤ N)
    (all : 100*(a.1.1+a.1.2+1) ≤ N) :
    Rescan.Room a (released a.1.2 l B) N := by
  have r := z.height_bound f
  have w := z.width
  apply ExitFile.room <;> omega

theorem record_limit (r₁ : Rescan.Room a (released a.1.2 l B) N)
    (c : B.2.2.1.count ≤ 200*N) : B.2.2.1.count ≤ 152*N*logFactor N := by
  have n := Broad.many r₁
  have t : 2 ≤ logFactor N := Nat.le_log_of_pow_le (by decide) (by change 4 ≤ N+2; omega)
  exact c.trans (by nlinarith)

end

end NR53.Wedge.Spin.Deferred.Ledger.Restore
