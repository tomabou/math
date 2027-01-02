import NR53.LapwingReturnOutput
import NR53.SanderlingBuilt
import NR53.TieLabBlockSolver
import NR53.WideLabEveryProgram

/-! Obtain the uniform numerical procedures from their algorithm theorems. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer.MiddleRun
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval Period Period.Bound
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
  {b d : Board F}
  {X : Snapshot x.1.rows x.1.pairs x.2.1}
  {T₀ : I → ℝ} {Q₀ : I → ℕ}
open Renew Period.Stock.Meter
variable {i : Call F}

variable {H : ℕ}
  {s t : Frame i} {j : ℕ}
open Wedge.Spin.Deferred.Ledger Hidden
variable {E : ℕ}
variable {Z W : Type} {v : I → Visit F} {src : I → Z} {middle : I → W}
open Restitch Phys Phys.Bands.Level
variable {a : I → Settings} {z : I → State F} {slots : I → Slim.Start F}
  {size : I → ℕ}
open Repair.Actual Phys.Uncut Phys.Uncut.Timeline.Track Recovery.Extract
variable {issuer : Issuer F} {solver : Sparse.Input F → Sparse.Stage F}
variable {r : Reader F δ E} {payload : I → State F} {term : I → Turn.Driver.Terminal F}
  {bill : I → ℝ}

open Wedge.Spin.Deferred

structure Kit (F : Type) [Field F] [DecidableEq F] (δ : ℝ) (E k : ℕ) where
  reader : Reader F δ E
  machine : Stock.Engine F k δ
  solver : Code F (Blocks.Task F) IDs
  factor : ℕ
  cover : Blocks.UniformCover δ solver factor
  width : 32 ≤ k

theorem kit (F : Type) [Field F] [DecidableEq F] (p : 0 < δ) (d : δ ≤ 1/2) :
    Nonempty (Kit F δ 6 32) := by
  obtain ⟨issuer⟩ := Uncut.issuer F
  obtain ⟨v⟩ := Wide.numerical issuer p
  obtain ⟨s,g⟩ := Forest.solver_exists v p d
  obtain ⟨e⟩ := Stock.engine F 32 p
  obtain ⟨m,c,t⟩ := Blocks.cover_algorithm F p
  exact ⟨⟨⟨issuer,s,v,p,d,g⟩,e,m,c,t,le_rfl⟩⟩

theorem provide (p : 0 < δ) (d : δ ≤ 1/2)
    (t : Kit F δ 6 32 → Premise F δ 6 false) :
    Nonempty (Solver F δ) := by
  obtain ⟨u⟩ := kit F p d
  exact with_periods p (watch_service u.reader) (t u)

end NR53.Branched.Rescan.Outer.MiddleRun
