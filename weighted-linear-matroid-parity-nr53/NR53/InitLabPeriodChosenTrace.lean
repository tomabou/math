import NR53.InitLabPeriodChosenDecision

/-! Read the next header or the final archive directly from the same reported value. -/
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
namespace Turn

section
variable {a : Turn F} {x : I → Turn F}
  {M j H₀ N₁ R₀ : I → ℕ}
variable {w z i : ℕ}
variable {f : Mem ℕ} {cut : ℕ} {c : I → ℕ} {fee : I → Mem ℕ}
variable {p : Bool}

theorem proceed_live (h : a.proceedWith e f w p = true)
    (d : (a.runChosen f w).drop e = true) :
    0 < ((a.runChosen f w).reversal e).live := by
  have u := (proceed_iff.mp h).2.2.2
  rw [ite_eq_left d] at u
  exact u.1

theorem proceeding_source (h : a.proceedWith e f w p = true) :
    (a.report e f w p).1.1.2 = (a.afterCall e f w).source := by
  let r := a.runChosen f w
  change (r.reroute e (r.within && p)).2 = (if r.drop e then r.rearmed e else r).source
  cases d : r.drop e with
  | true =>
    have m : r.material e (r.within && p) = true := by simp [material,d]
    simp only [ite_true,reroute,laterIssue,m]
    unfold Reversal.result
    rw [ite_eq_left (show 0 < (r.reversal e).live from proceed_live h d)]
    rfl
  | false =>
    have z : (r.within && p) = true := (proceeding_idle d).symm.trans h
    rw [z]
    simp only [reroute,laterIssue,material,d,ite_true,Bool.false_eq_true,ite_false]
    rfl

theorem classify_report (a : Turn F) (e : Stock.Engine F k δ)
    (f : Mem ℕ) (w : ℕ) (p : Bool) :
    (p && classify (a.report e f w p)) = a.proceedWith e f w p := by
  cases p
  · rfl
  let r := a.runChosen f w
  change (true && keep ((r.charges e,r.within && true),
    (r.laterIssue e (r.within && true)).2.2.2.2.2.2.1,a.arrived w)) =
    (true && keep ((r.charges e,r.within),(r.reversal e).live,a.arrived w))
  rw [Bool.and_true]
  cases d : r.drop e with
  | true => simp only [laterIssue,material,d,ite_self,ite_true]; rfl
  | false =>
    change (r.charges e).1 = false at d
    simp only [keep,d,Bool.false_eq_true,ite_false]

end

/-! The trace counts the terminal call. A nonmoving, nonshrinking internal call has a positive common width on its next segment. -/
section
open Finset
variable {M t : ℕ} {x : ℕ → Turn F} {w j c : ℕ → ℕ} {v : ℕ → X}
  {f : ℕ → Mem ℕ} {p : ℕ → Bool}

def visitTotal (x : ℕ → Turn F) (f : ℕ → Mem ℕ) (w : ℕ → ℕ) (k : ℕ) (δ : ℝ)
    (M : ℕ) (j : ℕ → ℕ) (n : ℕ) :=
  ∑ t ∈ range (n+1), (x t).visitCost (f t) k δ (w t) M (j t)

structure ChosenTrace (e : Stock.Engine F k δ) (x : ℕ → Turn F) (f : ℕ → Mem ℕ)
    (c w : ℕ → ℕ) (p : ℕ → Bool) (K M N : ℕ) (j : ℕ → ℕ) (rank H n : ℕ) : Prop where
  ready : ∀ t ≤ n, Checkpoint e (x t) K M N (j t) rank H (f t) (c t) (w t)
  next : ∀ t < n, x (t+1) = (x t).afterCall e (f t) (w t)
  stop : ∀ t ≤ n, (x t).proceedWith e (f t) (w t) (p t) = decide (t < n)
  progress : ∀ t < n, (x t).steps (w t) = 0 →
    ((x t).runChosen (f t) (w t)).drop e = false → 0 < w (t+1)

variable (s : ChosenTrace e x f c w p K M N j rank H n)
include s

theorem ChosenTrace.stopped : (x n).proceedWith e (f n) (w n) (p n) = false :=
  (s.stop n le_rfl).trans (decide_eq_false (lt_irrefl _))

theorem ChosenTrace.active (u : t < n) :
    (x t).proceedWith e (f t) (w t) (p t) = true :=
  (s.stop t u.le).trans (decide_eq_true u)

end

end Turn
end Bound

end NR53.Branched.Rescan.Period
