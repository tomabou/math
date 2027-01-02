import NR15.Tier.SignedTerminal
import NR15.Digit.Bare
import NR53.TieLabFrontSheet
import NR53.HeightFactor
import NR15.Flag.Light

/-! A signed digit uses the final physical frame of the *same*
ordinary digit call as its compacted output. The recovery index is
not part of the observational interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Branched NR53.Phase NR15.Digit
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}

def panel (x : Frame F) : Bare F := ((x.1.1,x.1.2.1,x.1.2.2.1),x.2)

abbrev depot (x : Frame F) := x.1.2.2.1.1
abbrev addr (x : Frame F) := x.1.2.2.1.2.2
abbrev table (t : Stage F) (x : Frame F) :=
  Tight.toBundle t.x x.1.1.1 (addr x) (depot x)

def pack (t : Stage F) (x : Frame F) : Carry F :=
  (x.1.1.1,x.2.1,(table t x).pack)

structure Completed (t : Stage F) (x : Frame F) : Prop where
  openFrame : Opened t.array.matrix t.charge (t.read x) x
  sums : Sums x
  empty : (t.read x).live = ∅

/-- A signed query is made only when every choice of marks leaves
one cheapest basis. Other stages need only their ordinary certificate. -/
def Strict (t : Stage F) : Prop :=
  ∀ a : Carry F, ∃ J : Selection t.x.pairs, CompletePairs t.x.matrix J ∧
    ∀ K, CompletePairs t.x.matrix K → K ≠ J → cost (currentCost t.x a) J < cost (currentCost t.x a) K

structure Record (s : Passes F σ) where
  x : Stage F → Frame F
  completed : ∀ t, Strict t → Completed t (x t)
  eq : ∀ t, s.next t = pack t (x t)
  degree : ℕ
  paid : Paced F Stage.input (fun t => panel (x t))
    (fun t => t.bill σ degree) (fun t => t.limit s.delay)
  delay : 1 ≤ s.delay
  small : ∀ t, Flag.Renew.Small (x t) (20*(t.pairs+t.rows))
  factor : ℕ
  short : ∀ t, ∃ j q : ℕ, Restart.Short (depot (x t)) (j * Rounds.increment q) ∧
    j ≤ factor * (t.pairs+t.rows) ∧ q ≤ factor * (t.pairs+t.rows)

end NR15.Tier.Study
