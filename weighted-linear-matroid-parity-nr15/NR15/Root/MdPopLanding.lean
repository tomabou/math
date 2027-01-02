import NR15.Root.MdPopPrefixes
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


def Landing (h : Pitch) (i : ℕ) (clocks : Mem ℕ) (S₀ : Selection r)
    (A : Mat F r p) (w : Fin p → ℤ) (L : Prices r ℓ)
    (X J Y : Selection p) (S : Selection r) (m : NR15.Chart.Marks F)
    (b : ℤ) (y : Bunch F) :=
  ∃ (task : Reprice.Task (Ordinary.Name p S₀) n)
    (I : Type) (_ : Fintype I) (_ : DecidableEq I) (k : ℕ)
    (P : Parent F I n k (mates (Branched.layout task))),
      ∃ D book side j g gate,
    y.1 = liveAt g book side ∧
    RunAt h (i+1) clocks task A w L P D Y S book side j g y.2.1 y.2.2 m ∧
    Nested.account w L Y S (P.due D) = b ∧
    Prior h.N h.H (h.far i+4) (2*h.depth i) (Branched.layout task) g X J Y gate ∧
    Tidy.Invoice n g.chart (· ∈ NR15.Marks.axes (Branched.layout task) X J)
      (totalCost h i (distance X Y))

theorem Delivered.landed {l : ℕ}
    (v : Delivered (n:=n) h i clocks S₀ A w L X J Y S m b
      (toll h (i+1) (distance X Y)) (full h (i+1) (distance X Y)) l y)
    (le : i ≤ h.d) : Landing (n:=n) h i clocks S₀ A w L X J Y S m b y := by
  obtain ⟨task,I,t₁,t₂,k,P,D,book,side,j,g,live,state,acct,relay⟩ :=
    v.more (toll_limit (Nat.succ_le_succ le) _) (full_limit le _)
  obtain ⟨⟨gate,o⟩,_,fee,_⟩ := relay.prev
  exact ⟨task,I,t₁,t₂,k,P,D,book,side,j,g,gate,live,state,acct,o,fee⟩

theorem Landing.settled (v : Landing (n:=n) h i clocks S₀ A w L X J Y S m b y) :
    ∃ task' : Reprice.Task (Ordinary.Name p S₀) n,
      NR15.Stairs.Settled h (i+1) clocks task' A w L Y S y m b := by
  obtain ⟨task,I,t₁,t₂,k,P,D,book,side,j,g,gate,live,state,acct,_⟩ := v
  exact ⟨task,I,t₁,t₂,k,P,D,book,side,j,g,live,state,acct⟩

end NR15.Root.Cargo.Pop
