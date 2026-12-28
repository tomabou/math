import GMP.Audit.Calendar
import GMP.Audit.Coefficient
import GMP.Audit.Cost
import GMP.Audit.Powers
import GMP.Audit.Sublinear
import GMP.Audit.Thick
import GMP.Bands
import GMP.Batch
import GMP.Contact
import GMP.Evolution
import GMP.Execution.GuardedTable
import GMP.Graphic
import GMP.Inspect
import GMP.Invoices
import GMP.Ownership.Access
import GMP.Locality
import GMP.PanelDriver
import GMP.Panels
import GMP.Panels.DecodeSigns
import GMP.Panels.Thick.Device
import GMP.Plugs
import GMP.Queries
import GMP.Queries.Digit.Change
import GMP.Refresh
import GMP.Room
import GMP.Strict.Solver
import GMP.Adaptive
import GMP.Shell.Lookup
import GMP.Solver.Combine
import GMP.Solver.Guarded
import GMP.Simplified.Solver
import GMP.Startup
import GMP.Time
import GMP.Time.ChunkCost
import GMP.Tour
/-!
# A deterministic algorithm for graphic matroid parity

Kazuki Matoya

`GMP.main` bounds the scalar events of one run on the original graph.
The first scan can be executed directly using `GMP.Screen.probe`.
-/
namespace GMP
open GMP.Panels

/-- The coordinate and entry computations at intermediate lengths
are implemented using the current rank reader. -/
theorem Third.supplies : Third.Provides := by
  intro W ask c
  obtain ⟨F,works,total,signed,_⟩ :=
    Thick.device ask c Tour.History.checkedCurrent FrozenChart.rankBudget 2
  exact ⟨F,works,total,signed⟩

theorem Third.three_name_program : Shelf.Conditional .third := Third.program Third.supplies

/-- All five batch bodies and the four ordered operations are fixed
before the input is supplied. -/
theorem uniform_solver :
    ∃ p : Shelf.Programs, Solves (Capped.solver (Shelf.backend p Search.U1.methods)) :=
  combine Third.three_name_program

/-- The successful branch can be run without the continuation. -/
theorem screened : Screen.Guaranteed := by
  obtain ⟨_,solves⟩ := uniform_solver
  exact Screen.guarantee (scalar_of_target ⟨_,solves⟩)

/-- There exists one deterministic, terminating and checked procedure
finding a maximum feasible set in O(n + m √n log(2n)) time. -/
theorem main : MainStatement := by
  apply Screen.solve
  exact screened

/-- Scalar events with the equivalent degree-one forest criterion. -/
theorem scalar : ScalarTarget := main_iff.mp main

/-- A checked result-cost function in the fixed-record notation. -/
theorem checked : Target := scalar_iff.mpr scalar

/-- The fixed-record count is itself the length of the event sequence. -/
theorem primitive_trace : TraceTarget := trace_iff.mp checked

/-- A vertex count and an in-range flat array need no auxiliary data.
The numerical run and the event trace agree even on malformed arrays. -/
theorem raw : Endpoints.RawTarget := Endpoints.raw_iff.mp checked

/-- In-range accesses, nonzero divisors and initialization by appends. -/
theorem guarded : GuardedStatement := guarded_iff.mpr main

/-- Constant work for each structural visit and each scalar event can
be included without changing the program or its asymptotic guarantee. -/
theorem overhead : OverheadStatement := overhead_of_main main

/-- Four executable stopping tests with a common continuation.
For any fixed cutoff the result holds for arbitrary graph sizes. -/
theorem observable (L : ℕ) : Shortcut.Guaranteed (Shortcut.tests L) := by
  obtain ⟨_,solves⟩ := uniform_solver
  exact Shortcut.all_sizes L (scalar_of_target ⟨_,solves⟩)

/-- Index literals are zero and one. The same program uses explicit
guards, initializes by append and accounts for structural work. -/
theorem unit_literals : UnitLiteralStatement := unit_literals_of_main main

/-- Validate all addresses, including the sparse library. The caller
and all three library bodies have only zero and one as index literals. -/
theorem safe_access : SafeAccessStatement := safe_access_of_units unit_literals

/-- Simplifying before the first greedy scan gives a simultaneous
bound in the original dimensions and the surviving dimensions. -/
theorem simplified : SimplifiedStatement := by
  obtain ⟨_,_,_,pos,ok⟩ := Shelf.assemble Records.short_program Press.two_name_program
    Third.three_name_program Sunrise.plain_program Sunrise.packed_program
  obtain ⟨_,nonnegative,bound⟩ := Capped.reduced_bound
    (Shelf.implementation Search.U1.nonneg pos Search.U1.correct ok)
  exact simplified_of_reduced nonnegative bound

/-- A single run with the joint rate and an exact scalar account.
The cutoff for the four tests refers to surviving pair types. -/
theorem compact (L : ℕ) : Compact.Priced L :=
  Compact.priced L (Compact.all_sizes L (observable L))

/-- The trial cutoff grows logarithmically with the input size.
On the admitted branch the entire computation has a linear charge. -/
theorem adaptive (L : ℕ) : Adaptive.Guaranteed L :=
  Adaptive.all_sizes L (compact L)

/-- The first scan reads at least four entries per label. If all pairs
form a forest, each single position can force a different optimum. -/
theorem sensitive : Execution.Locality.Profile :=
  Execution.Locality.profile screened

/-- The guarded program validates all sparse accesses, builds the fixed
constants and reads the actual endpoints in its certified initial pass. -/
theorem safeguarded : Execution.Strict.Statement :=
  Execution.Strict.solve screened

end GMP

