import NR15.Flag.PairCost
import NR15.Flag.BundleComplete
import NR15.Flag.BundleEmission
import NR15.Flag.RosterPay

/-! One physical issue invokes the uniform solver exactly once.
It then installs the new roster and support records. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Relay
open NR53 NR15.Run Finset NR15.Root NR15.Root.Loom NR15.Root.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type} {T : ι → ℝ} {n : ℕ} {t : ℝ}


abbrev Solver (F : Type) [Field F] [DecidableEq F] :=
  Index.Job F (NR15.Root.TF.Request F) (Package F)
abbrev Input (F : Type) :=
  ((PairGrid.Input F × Mem F) × Mem ℕ × Mem ℤ) ×
  (ℕ × ℕ) × Bundle.Packet × Mem ℕ × TagTree.Array

def data (x : Input F) := x.1.1.1
def desk (x : Input F) := (data x).1
def limit (x : Input F) := x.2.1.1
def height (x : Input F) := x.2.1.2
def heavy (x : Input F) := x.2.2.1
def labels (x : Input F) := x.2.2.2.1
def old (x : Input F) := x.2.2.2.2
def request (x : Input F) : NR15.Root.TF.Request F :=
  (((PairGrid.seed (data x),x.1.1.2),x.1.2),limit x,true,(desk x).2.2)
def answer (x : Input F) (s : Package F) : Roster.Sheet F := ((heavy x).1,s)
def envelope (x : Input F) (s : Package F) : Bundle.Input F :=
  (Bundle.delivery (answer x s) (limit x) (height x),labels x,old x)
def done (x : Input F) (s : Package F) : Bundle.Block F := Bundle.emit (envelope x s)

open PairGrid (group)
structure Sized (x : Input F) (t : ℝ) : Prop where
  lo : 1 ≤ t
  total : ((desk x).1.1.1:ℝ) ≤ t
  full : (Numerical.Tile.cells (group (desk x)).1.1 (group (desk x)).2.2:ℝ) ≤ t
  black : (Numerical.Tile.cells (group (desk x)).1.2 (group (desk x)).2.1:ℝ) ≤ t
  heavy : (Bundle.count (Relay.heavy x):ℝ) ≤ t

structure Cost (x : Input F) (s : Package F) (w : ℕ) (t : ℝ) : Prop extends Sized x t where
  unit : 1 ≤ w
  pay : (Wires.len s.1.1:ℝ) * (w:ℝ) ≤ t
  other : ((Wires.outside s.1).1:ℝ) ≤ t
  width : ∀ i < Wires.len s.1.1, (Wires.arms s.1 i).1 ≤ w

def Runs (J : Solver F) (x : Input F) (y : Bundle.Block F) (t : ℝ) :=
  ∃ n s w, J.Runs (request x) s n ∧ (n:ℝ) ≤ t ∧ Cost x s w t ∧ done x s = y

end NR15.Flag.Ordered.Relay

