import NR15.Root.MdPopReport
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Cargo.Pop
open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Phys
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR15.Root.Solo NR15.Root.Solo.Relaunch NR53.Branched.Rescan.Period
open NR15.Flag.Macro NR15.Flag.Macro.Migrate
open NR15.Flag.Lookahead NR15.Flag.Tail NR15.Run
open NR15.Stairs NR15.Tenure NR15.Payments
open Finset Matrix Module Skew
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n p r ℓ B i k j f t D C : ℕ} [NeZero n]
  {h : Pitch} {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r ℓ} {S S₀ : Selection r}
  {task : Reprice.Task (Ordinary.Name p S₀) n}
  {X J Y Z : Selection p} {x z : Mem Bool} {clocks : Mem ℕ}
  {y : Bunch F} {m : NR15.Chart.Marks F} {b : ℤ} {δ : ℝ}
  {solver : NR53.Recovery.Book.Solver F}
set_option maxRecDepth 5000
set_option maxHeartbeats 2800000
set_option quotPrecheck false
local notation "plan₁" => beginAt h n p r y x z j f t
local notation "st₁" => (plan₁).trail solver
local notation "end₁" => (plan₁).extent solver
local notation "choose₁" => (plan₁).selection solver
local notation "dist₁" => (plan₁).total solver
local notation "init₁" => oldMark p x
local notation "exit₁" => (plan₁).exit solver

open NR15.Flag.StaticCost
local notation "last₁" => oldMark p (exit₁).2.2.1
local notation "prior₁" => oldMark p (exit₁).2.2.2
local notation "gap₁" => distance (init₁) (last₁)
local notation "bunch₁" => (exit₁).2.1

theorem lookahead
    (v : NR15.Stairs.Settled h 0 clocks task A w L (init₁) S y m b)
    (permit : Permit h n p r B clocks y)
    (dt : 0 < δ) (δ₁ : δ ≤ 1) (ok : NR53.Recovery.Book.Double.Solves δ solver C)
    (pos : 0 < t) (len : 0 < D) (factor : 1 ≤ f) (inside : j+D ≤ h.d)
    (large : (h.d+1)*h.rows ≤ f^D) :
    ∃ i e, (exit₁).1 = i+1 ∧ j ≤ i ∧ i < j+D ∧
    NR15.Flag.Lookahead.count (init₁) (last₁) (oldMark p z) ≤
      f * max t (NR15.Flag.Lookahead.count (init₁) (prior₁) (oldMark p z)) ∧
    NR15.Payments.Stack.Flow h.d y.2.2 (bunch₁).2.2 (i+1) e ∧
    (plan₁).Cleared δ solver C (opening δ h.N h.H (h.width (i+1)) e B (ceiling h (gap₁))) ∧
    (gap₁) ≤ (i+1)*h.rows ∧
    Stable (init₁) (prior₁) (last₁) ∧
    Landing (n:=n) h i clocks S₀ A w L (init₁) (prior₁) (last₁) S m b (bunch₁) := by
  obtain ⟨u,v₀,stop⟩ := (plan₁).stopping solver D pos len factor inside large
    (fun k q => (prefixes (z:=z) (j:=j) (f:=f) (t:=t) v permit dt δ₁ ok q).1.2)
  change j < (end₁) at u
  change (end₁) ≤ j+D at v₀
  let i := (end₁)-1
  have term : (end₁) = i+1 := by omega
  obtain ⟨e,r₁,r₂⟩ := report (z:=z) (j:=j) (f:=f) (t:=t) v permit dt δ₁ ok term
  exact ⟨i,e,r₁,by omega,by omega,stop,r₂⟩

end NR15.Root.Cargo.Pop
