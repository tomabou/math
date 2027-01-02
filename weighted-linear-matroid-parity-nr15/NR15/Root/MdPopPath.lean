import NR15.Root.MdPopAdvance
import NR15.Root.MdPopPurchased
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

structure Permit (h : Pitch) (n p r B : ℕ) (clocks : Mem ℕ) (y : Bunch F) : Prop where
  size : ∀ i ≤ h.d, Conditions h i n p r B
  fresh : Fresh h.P h.d clocks
  safe : ∀ (u : Mem ℕ) i e, i ≤ h.d →
    NR15.Payments.Stack.Flow h.d y.2.2 u i e → u i ≤ h.H*h.H/4

def Progress (s : March F) (δ : ℝ) (solver : NR53.Recovery.Book.Solver F)
    (C B k : ℕ) :=
  s.Purchased δ solver C B k ∧ s.total solver k ≤ k*s.scale.rows

theorem Progress.start (s : March F) (δ : ℝ) (solver : NR53.Recovery.Book.Solver F)
    (C B : ℕ) : Progress s δ solver C B 0 := by
  refine ⟨March.Purchased.start s δ solver C B,?_⟩
  simp [March.total,distance]

def Steps (h : Pitch) (i : ℕ) (clocks : Mem ℕ) (S₀ : Selection r)
    (A : Mat F r p) (w : Fin p → ℤ) (L : Prices r ℓ) (S : Selection r)
    (y : Bunch F) (m : NR15.Chart.Marks F) (b : ℤ) (x z : Mem Bool) (j f t : ℕ)
    (δ : ℝ) (solver : NR53.Recovery.Book.Solver F) (C B : ℕ) :=
  let s := beginAt h n p r y x z j f t
  Progress s δ solver C B i ∧
  Current (n:=n) h i clocks S₀ A w L (oldMark p x) (s.selection solver i) S m b
    (toll h i (s.total solver i)) (full h i (s.total solver i)) (s.trail solver i).1

theorem Steps.start
    (v : NR15.Stairs.Settled h 0 clocks task A w L (init₁) S y m b)
    (z : Mem Bool) (j f t : ℕ) (δ : ℝ) (solver : NR53.Recovery.Book.Solver F) (C B : ℕ) :
    Steps (n:=n) h 0 clocks S₀ A w L S y m b x z j f t δ solver C B := by
  let s := beginAt h n p r y x z j f t
  have ht : s.total solver 0 = 0 := by simp [March.total,distance]
  refine ⟨Progress.start ..,?_⟩
  rw [ht]
  simp only [toll,full,zero_mul,add_zero,mul_zero]
  exact current_start v

end NR15.Root.Cargo.Pop
