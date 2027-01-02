import NR15.Tier.UeSolver
import NR53.UncutIssued
import NR15.Tier.HcRoof
import NR15.Exception.Done
import NR15.Anchor.Book
import NR15.Tier.KwDay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Anchor


open NR53 NR53.Snapshot NR53.Branched NR53.Forest NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset NR15.Stairs NR15.Root.Cargo
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phase NR53.Substitute.Pool NR15.Boundary NR15.Ride
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j i p r f u : ℕ}
  {V W : t.Snapshot} {X Y Z K J H : Selection t.pairs} {S S₀ : Selection t.rows}
  {b z : Port.Book F} {h : Pitch} {clocks : Mem ℕ} {y : Bunch F} {m : Chart.Marks F}
  {ν : ℤ}
local notation "A" => t.array.matrix
local notation "R" => radius t
local notation "cost₀" => markedCost t.charge V.marks


open NR53.Repair.Actual NR53.Repair.Actual.Forest NR53.Recovery NR53.Recovery.Book.Double
open NR53.Phys NR15.Root.Solo NR15.Root.Solo.Direct

structure Tools (F : Type) [Field F] [DecidableEq F] (δ : ℝ) where
  ex : NR15.Exception.Solver.{0} F
  solver : Sparse.Input F → Sparse.Stage F
  root : Book.Solver F
  C : ℕ
  issuer : Uncut.Issuer F
  hot : HotSolves solver
  roof : Roof.Solves δ root C
  pos : 0 < δ
  small : δ ≤ 1

theorem tools_exist (F : Type) [Field F] [DecidableEq F] (p : 0 < δ) (l : δ ≤ 1) :
    Nonempty (Tools F δ) := by
  obtain ⟨r,c,u⟩ := Roof.program F p
  exact ⟨⟨NR15.Exception.solution F,hot F,r,c,Classical.choice (Uncut.issuer F),hot_solves F,u,p,l⟩⟩

variable (a : Tools F δ)

def single (t : Stage F) (h : Pitch) (n : ℕ) [NeZero n] (y : Bunch F) (b : Port.Book F) :=
  Direct.once a.ex a.solver a.root h n t.pairs t.rows (storage y b)

def load (t : Stage F) (h : Pitch) (n : ℕ) (y : Bunch F) (b : Port.Book F) :=
  Direct.fee a.root h n t.pairs (storage y b)

def admitted (t : Stage F) (h : Pitch) (n B : ℕ) [NeZero n] (y : Bunch F) (b : Port.Book F) :=
  Direct.Safe a.ex a.solver a.root a.C δ h n t.pairs t.rows B (storage y b)


end NR15.Anchor
