import NR15.Root.MdPopOpened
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


theorem prefixes
    (v : NR15.Stairs.Settled h 0 clocks task A w L (init₁) S y m b)
    (permit : Permit h n p r B clocks y)
    (dt : 0 < δ) (δ₁ : δ ≤ 1) (ok : NR53.Recovery.Book.Double.Solves δ solver C)
    (q : i ≤ h.d+1) : Steps (n:=n) h i clocks S₀ A w L S y m b x z j f t δ solver C B := by
  induction i with
  | zero => exact Steps.start v z j f t δ solver C B
  | succ i ih =>
    obtain ⟨p,l,a⟩ := (ih (by omega)).opened permit dt δ₁ ok (by omega)
    exact ⟨p,a.next⟩

end NR15.Root.Cargo.Pop
