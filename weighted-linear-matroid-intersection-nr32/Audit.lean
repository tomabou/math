import WLMI

/-!
# Checking the public result against the expanded specification

This example must be a direct instance of the main theorem. In particular, its
cost expression uses the second projection of the very same run as its answers.
-/

open WLMI

example :
    ∃ (C d D : ℕ) (p : Setup.Compiler),
      ∀ (r n : ℕ) (K : Type u) [Field K] [DecidableEq K]
        (A B : Fin r → Fin n → K) (v : Fin n → ℝ),
      let x := (A,B,v)
      let chosen := fun b : Fin n → Bool => Finset.univ.filter (fun i => b i = true)
      let weight := fun s : Finset (Fin n) => ∑ e ∈ s, v e
      let common := fun s : Finset (Fin n) =>
        LinearIndependent K (fun e : s => fun i => A i e.val) ∧
        LinearIndependent K (fun e : s => fun i => B i e.val)
      let basis := fun s : Finset (Fin n) => ∃ e : Fin r ≃ s,
        (Matrix.of (fun i j => A i (e j).val)).det *
        (Matrix.of (fun i j => B i (e j).val)).det ≠ 0
      let N := max 1 n
      let R := max 1 r
      (∀ w : Tape p r n,
        let y := run p x w
        let M := chosen y.1.2.1
        let F := chosen y.1.2.2
        ((match y.1.1 with
          | none => ¬ ∃ s, basis s
          | some b => basis (chosen b) ∧
              ∀ s, basis s → weight s ≤ weight (chosen b)) ∧
          ((common M ∧ ∀ s, common s → s.card = M.card → weight s ≤ weight M) ∧
            ∀ s, common s → s.card ≤ M.card) ∧
          (common F ∧ ∀ s, common s → weight s ≤ weight F)) ∧
        y.2 ≤ D * N * R^3) ∧
      (∑ w : Tape p r n, ((run p x w).2 : ℝ)) / (2:ℝ)^(p.run (r,n)).1.1.source.bits ≤
        (C:ℝ) * N * R * Real.sqrt R * (Nat.clog 2 (2*R) : ℝ)^d := by
  obtain ⟨C,d,D,p,h⟩ := WLMI.uniform
  refine ⟨C,d,D,p,?_⟩
  intro r n K _ _ A B v
  have hx := h r n K (A,B,v)
  refine ⟨hx.1,?_⟩
  have ht := hx.2
  unfold expectation at ht
  rw [tape_size, Nat.cast_pow, Nat.cast_ofNat] at ht
  exact ht

/- Check all cost components before assuming anything about the solver. -/
example (p : Setup.Compiler) (r n : ℕ) (K : Type u) [Field K] [DecidableEq K]
    (x : Input K r n) (w : Tape p r n) :
    let g := p.run (r,n)
    let d := g.1.1
    let t := g.1.2
    (run p x w).2 =
      g.2 + (9 + 2*r*(5+4*n) + 4*n) + d.source.cost + 1 +
        (t.schedule (.prod (Twin.inputValue x) (d.load w))).eval.2 +
        (9 + 3*(1+n*(4+6*r))) := by
  simp only [run_cost,Twin.steps_eval,Model.addCost,ioTime,Ingest.time,Readout.time,Readout.price]
  ring

/- The universal bound has an operational interpretation. Observe the
input, random draws and solver through a finite step budget, reserving
the independently verified cost of generation and readout. -/
open Model.Log in
example (p : Setup.Compiler) (r n : ℕ) (K : Type u) [Field K] [DecidableEq K]
    (x : Input K r n) (w : Tape p r n) (budget : ℕ) :
    let g := p.run (r,n)
    let body := Model.Log.bind (Ingest.load x) fun a => Twin.drive g.1 a w
    (watch budget body).eval.1.map (fun v => (Readout.emit r n v).eval.1) =
      if (run p x w).2 ≤ g.2 + budget + Readout.time r n then some (run p x w).1
      else none := by
  simp only [eval_watch,eval_bind,Model.addCost,run,Readout.emit_time]
  split <;> split <;> first | rfl | omega

/- The primitive tables have positive costs, including an independent bit.
The tape cost includes every leaf and the array or pair assembly. -/
example (a : Twin.Instruction) : 1 ≤ a.ticks ∧ a.ticks ≤ 2 := by
  cases a <;> simp [Twin.Instruction.ticks]

example {Ω : Type} (s : LV.Source Ω) : s.bits ≤ s.cost := by
  induction s with
  | empty | fair => simp [LV.Source.bits,LV.Source.cost]
  | pair p q hp hq =>
    simp only [LV.Source.bits,LV.Source.cost]
    omega
  | array n p h =>
    simp only [LV.Source.bits,LV.Source.cost]
    exact (Nat.mul_le_mul_left n (h.trans (Nat.le_add_right _ 3))).trans (Nat.le_add_left ..)

/- Typed and erased interruptible executions produce the same answer and
duration, including when one of their subroutines is interrupted. -/
open Twin in
example {K X Y : Type} [Field K] [DecidableEq K]
    {I : Link X X} {J : Link Y Y} {c : Model.Cmd K X Y}
    (h : Program (base (@Eq K)) I J c c) (x : X) :
    ((tree c).schedule (I.repr (K:=K) x)).eval =
      paint (J.repr (K:=K)) (c.schedule x).eval := by
  rw [Model.Cmd.schedule_eq]
  exact h.erased x

example {Ω : Type} (s : LV.Source Ω) :
    (Twin.draw s).source.bits = s.bits ∧ (Twin.draw s).source.cost = s.cost :=
  ⟨Twin.tape_bits s, Twin.tape_cost s⟩

example {X Y : Setup.SortTag} (a : Setup.Prim X Y) :
    0 < Setup.Gen.ticks a ∧ Setup.Gen.ticks a ≤ 4 :=
  ⟨Setup.Gen.ticks_pos a, Setup.Gen.ticks_le a⟩

/- No resource, operand, level or coefficient hypothesis is available here.
Both clauses refer to the same compiler, and the second includes both sides
of every completed primitive on every tape, even inside an aborted trial. -/
example :
    ∃ (C d D M e : ℕ) (p : Setup.Compiler),
    (∀ (r n : ℕ) (K : Type u) [Field K] [DecidableEq K] (x : Input K r n),
      (∀ ξ : Tape p r n, Optimal x (run p x ξ).1 ∧
        (run p x ξ).2 ≤ D * max 1 n * (max 1 r)^3) ∧
      expectation p x ≤ (C:ℝ) * (max 1 n : ℕ) * (max 1 r : ℕ) *
        Real.sqrt (max 1 r : ℕ) * (Nat.clog 2 (2*max 1 r) : ℝ)^d) ∧
    ∀ r n (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n),
      let x : Input ℚ r n := (A,B,fun i => (w i : ℝ))
      let b := M * (History.inputBits A B w)^e
      let digits := fun z : History.V =>
        (∀ q : ℚ, WeightBits.Inside (.field q) z →
          q.num.natAbs.log2 + 2 + (q.den.log2 + 1) ≤ b) ∧
        (∀ y : ℝ, WeightBits.Inside (.real y) z → ∃ q : ℚ, y = (q : ℝ) ∧
          q.num.natAbs.log2 + 2 + (q.den.log2 + 1) ≤ b) ∧
        (∀ i : ℤ, WeightBits.Inside (.int i) z → i.natAbs.log2 + 2 ≤ b) ∧
        (∀ i : ℕ, WeightBits.Inside (.nat i) z → i.log2 + 1 ≤ b)
      Optimal x (run p x ξ).1 ∧ (run p x ξ).2 ≤ D * max 1 n * (max 1 r)^3 ∧
      (∀ a ∈ WeightBits.SetupBits.history p (r,n), a.peak.log2 + 2 ≤ b) ∧
      (WeightBits.drawPeak (p.run (r,n)).1.1).log2 + 1 ≤ b ∧
      (WeightBits.treePeak (p.run (r,n)).1.2).log2 + 2 ≤ b ∧
      (∀ u ∈ (History.body p x ξ).events, digits u.2 ∧ digits (u.1.apply u.2)) ∧
      digits (History.body p x ξ).erase.eval.1 := by
  obtain ⟨C,d,D,M,e,p,h,hq⟩ := WLMI.uniform_rational.{u}
  refine ⟨C,d,D,M,e,p,h,?_⟩
  intro r n A B w ξ
  obtain ⟨ho,ht,hb⟩ := (hq r n A B w).2 ξ
  exact ⟨ho,ht,hb.setupDigits,hb.sourceDigits,hb.literalDigits,hb.at_event,hb.returned⟩

#check WLMI.uniform_rational
#print axioms WLMI.uniform_rational
#print axioms WLMI.Setup.prepared_sourced
#print axioms WLMI.History.PolynomialTotal.binary
#print axioms WLMI.History.BinaryRun.at_event
#print axioms WLMI.History.BinaryRun.returned
#print axioms WLMI.NumberHeight.Tame.executed
#print axioms WLMI.ThreadBits.Indexing.search
#print axioms WLMI.ThreadBits.Indexing.products
#print axioms WLMI.ThreadBits.Indexing.supply
#print axioms WLMI.ThreadBits.equipped_source
#print axioms WLMI.ThreadBits.Digits.compose
#print axioms WLMI.ThreadBits.Sourced.closed
#print axioms WLMI.ThreadBits.Sourced.polynomial
#print axioms WLMI.ThreadBits.ClosedChecks.polynomial
#print axioms WLMI.ThreadBits.ClosedBound.candidates
#print axioms WLMI.ThreadBits.Scanning.level
#print axioms WLMI.ThreadBits.TileChecks.device
#print axioms WLMI.ThreadBits.RapidChecks.concrete
#print axioms WLMI.History.BinaryRun.widest
#print axioms WLMI.ThreadBits.EpochChecks.MenuReady.run
#print axioms WLMI.ThreadBits.Digits.uniform
#check WLMI.uniform
#check WLMI.uniform_trace
#print axioms WLMI.uniform_trace
#print axioms WLMI.Setup.prepared_routed
#print axioms WLMI.Setup.linear_family
#print axioms WLMI.Setup.simple_polynomial
#print axioms WLMI.Setup.Routed.polynomialOn
#print axioms WLMI.Setup.Route.outside
#print axioms WLMI.Setup.Routed.polynomial
#print axioms WLMI.Setup.CandidateBound.trials
#print axioms WLMI.Setup.safe_guarded
#print axioms WLMI.Setup.Methods.checked
#print axioms WLMI.Setup.review_bound
#print axioms WLMI.Setup.safe_retry
#print axioms WLMI.Setup.tall_bound
#print axioms WLMI.TallBits.surround_complete
#print axioms WLMI.TallBits.square_bound
#print axioms WLMI.WideBits.wide
#print axioms WLMI.GaussBits.fast
#print axioms WLMI.ProductBits.Ordinary.wide
#print axioms WLMI.PivotBits.TraceCheck.deterministic_trace
#print axioms WLMI.PivotBits.TraceCheck.certain_size
#print axioms WLMI.FieldHeight.invoke_radix
#print axioms WLMI.FieldHeight.invoke_mix
#print axioms WLMI.FieldHeight.invoke_roll
#print axioms WLMI.FieldHeight.Invoked.both
#print axioms WLMI.BodyHeight.real_levels_only
#print axioms WLMI.Setup.watched_bind
#print axioms WLMI.Setup.radix_ready
#print axioms WLMI.Setup.mix_ready
#print axioms WLMI.Setup.prepare_bound
#print axioms WLMI.GateBits.actual
#print axioms WLMI.GateBits.roll_ready
#print axioms WLMI.ThreadBits.Product.wide
#print axioms WLMI.ThreadBits.Inverse.fast
#print axioms WLMI.ThreadBits.SolverBound.candidates
#print axioms WLMI.ThreadBits.Recursive.bound
#print axioms WLMI.ThreadBits.LocalChecks.polynomial
#print axioms WLMI.ThreadBits.LocalChecks.recursive
#print axioms WLMI.ThreadBits.LongTerms.solve
#print axioms WLMI.ThreadBits.NearTerms.run
#print axioms WLMI.ThreadBits.DenseTerms.paired
#print axioms WLMI.ThreadBits.SparseChecks.Sound.phase
#print axioms WLMI.ThreadBits.SpineChecks.Sound.phase
#print axioms WLMI.ThreadBits.Fitting.fitters
#print axioms WLMI.ThreadBits.Transfer.dense_le
#print axioms WLMI.ThreadBits.Transfer.wide_le
#print axioms WLMI.ThreadBits.Transfer.product_le
#print axioms WLMI.ThreadBits.Transfer.dense_fee_le
#print axioms WLMI.Weave.CommonProduct.trace
#print axioms WLMI.Weave.CommonProduct.safe
#print axioms WLMI.Weave.CommonProduct.clocked
#print axioms WLMI.Setup.prepared_polynomial
#print axioms WLMI.History.polynomial_of_charges
#print axioms WLMI.Uniform.Rational.all_formulas
#print axioms WLMI.Height.Lineage.bound
#print axioms WLMI.uniform
#print axioms WLMI.Setup.prepared
#print axioms WLMI.Setup.setup_bound
#print axioms WLMI.Twin.exact_cost
#print axioms WLMI.tape_size
#print axioms WLMI.Ingest.load_eval
#print axioms WLMI.Readout.emit_eval
#print axioms WLMI.run_cost
#print axioms WLMI.report_run
#print axioms WLMI.deterministic_bound
#print axioms WLMI.Model.Cmd.schedule_eq
#print axioms WLMI.Twin.Program.erased
#print axioms WLMI.Model.Log.eval_watch
#print axioms WLMI.Design.generated_products

/- Audit the public arithmetic and trace statements and the local
lemmas used in the mathematical bit analysis. The root list includes the
observers, formula generation, elimination, guarded rounds and the actual
coordinate programs. -/
set_option maxHeartbeats 16000000 in
open Lean in
private def auditRoots : List Name := [
  ``WLMI.uniform_rational,
  ``WLMI.Setup.prepared_sourced,
  ``WLMI.History.PolynomialTotal.binary,
  ``WLMI.History.BinaryRun.at_event,
  ``WLMI.History.BinaryRun.returned,
  ``WLMI.NumberHeight.Tame.executed,
  ``WLMI.ThreadBits.Indexing.search,
  ``WLMI.ThreadBits.Indexing.products,
  ``WLMI.ThreadBits.Indexing.supply,
  ``WLMI.ThreadBits.equipped_source,
  ``WLMI.ThreadBits.Digits.compose,
  ``WLMI.ThreadBits.Sourced.closed,
  ``WLMI.ThreadBits.Sourced.polynomial,
  ``WLMI.ThreadBits.ClosedChecks.polynomial,
  ``WLMI.ThreadBits.ClosedBound.candidates,
  ``WLMI.ThreadBits.Scanning.level,
  ``WLMI.ThreadBits.TileChecks.device,
  ``WLMI.ThreadBits.RapidChecks.concrete,
  ``WLMI.History.BinaryRun.widest,
  ``WLMI.ThreadBits.EpochChecks.MenuReady.run,
  ``WLMI.ThreadBits.Digits.uniform,
  ``WLMI.uniform, ``WLMI.uniform_trace,
  ``WLMI.Setup.prepared_routed,
  ``WLMI.Setup.linear_family,
  ``WLMI.Setup.simple_polynomial,
  ``WLMI.Setup.Routed.polynomialOn,
  ``WLMI.Setup.Route.outside,
  ``WLMI.Setup.Routed.polynomial,
  ``WLMI.Setup.CandidateBound.trials,
  ``WLMI.Setup.safe_guarded,
  ``WLMI.Setup.Methods.checked,
  ``WLMI.Setup.review_bound,
  ``WLMI.Setup.safe_retry,
  ``WLMI.Setup.tall_bound,
  ``WLMI.TallBits.surround_complete,
  ``WLMI.TallBits.square_bound,
  ``WLMI.WideBits.wide,
  ``WLMI.GaussBits.fast,
  ``WLMI.ProductBits.Ordinary.wide,
  ``WLMI.PivotBits.TraceCheck.deterministic_trace,
  ``WLMI.PivotBits.TraceCheck.certain_size,
  ``WLMI.FieldHeight.invoke_radix,
  ``WLMI.FieldHeight.invoke_mix,
  ``WLMI.FieldHeight.invoke_roll,
  ``WLMI.FieldHeight.Invoked.both,
  ``WLMI.BodyHeight.real_levels_only,
  ``WLMI.Setup.watched_bind,
  ``WLMI.Setup.radix_ready,
  ``WLMI.Setup.mix_ready,
  ``WLMI.Setup.prepare_bound,
  ``WLMI.GateBits.actual,
  ``WLMI.GateBits.roll_ready,
  ``WLMI.ThreadBits.Product.wide,
  ``WLMI.ThreadBits.Inverse.fast,
  ``WLMI.ThreadBits.SolverBound.candidates,
  ``WLMI.ThreadBits.Recursive.bound,
  ``WLMI.ThreadBits.LocalChecks.polynomial,
  ``WLMI.ThreadBits.LocalChecks.recursive,
  ``WLMI.ThreadBits.LongTerms.solve,
  ``WLMI.ThreadBits.NearTerms.run,
  ``WLMI.ThreadBits.DenseTerms.paired,
  ``WLMI.ThreadBits.SparseChecks.Sound.phase,
  ``WLMI.ThreadBits.SpineChecks.Sound.phase,
  ``WLMI.ThreadBits.Fitting.fitters,
  ``WLMI.ThreadBits.Transfer.dense_le,
  ``WLMI.ThreadBits.Transfer.wide_le,
  ``WLMI.ThreadBits.Transfer.product_le,
  ``WLMI.ThreadBits.Transfer.dense_fee_le,
  ``WLMI.Weave.CommonProduct.trace,
  ``WLMI.Weave.CommonProduct.safe,
  ``WLMI.Weave.CommonProduct.clocked,
  ``WLMI.Setup.prepared_polynomial, ``WLMI.Setup.SmallSetup.with_body,
  ``WLMI.History.erase_observe, ``WLMI.History.actual,
  ``WLMI.History.PolynomialBits.total, ``WLMI.BodyHeight.certificate,
  ``WLMI.BodyHeight.criterion, ``WLMI.BodyHeight.levels_only, ``WLMI.BodyHeight.search,
  ``WLMI.BodyHeight.engines, ``WLMI.BodyHeight.fit, ``WLMI.BodyHeight.concrete_search,
  ``WLMI.BodyHeight.opening_plan, ``WLMI.BodyHeight.continue_prices,
  ``WLMI.BodyHeight.undo_prices, ``WLMI.BodyHeight.final_prices,
  ``WLMI.FieldHeight.criterion, ``WLMI.FieldHeight.Expression.cleared,
  ``WLMI.FieldHeight.decode, ``WLMI.FieldHeight.first_path,
  ``WLMI.FieldHeight.second_path, ``WLMI.FieldHeight.third_path,
  ``WLMI.FieldHeight.retained_first, ``WLMI.FieldHeight.retained_second,
  ``WLMI.FieldHeight.retained_third,
  ``WLMI.History.polynomial_of_charges, ``WLMI.WeightBits.Execution.compiler,
  ``WLMI.WeightBits.Trace.common, ``WLMI.WeightBits.Prices.height,
  ``WLMI.Uniform.Equation.irreducible, ``WLMI.Uniform.Rational.simulation,
  ``WLMI.Uniform.Rational.all_formulas, ``WLMI.Uniform.Rational.random_program,
  ``WLMI.Uniform.Rational.mixed_height, ``WLMI.Uniform.Rational.inversion_run,
  ``WLMI.Uniform.Rational.multiplication_run, ``WLMI.Uniform.Rational.elimination,
  ``WLMI.Height.Lineage.bound, ``WLMI.Height.Lineage.padded,
  ``WLMI.Height.ProgramPath.bound, ``WLMI.Height.ProgramPath.padded,
  ``WLMI.Height.ProgramPath.reduced, ``WLMI.Height.Ticket.compiled,
  ``WLMI.Height.Local.denseCallSafe, ``WLMI.Height.Local.wideCallSafe,
  ``WLMI.Height.Origin.submitted, ``WLMI.Height.Origin.dCombine, ``WLMI.Height.Origin.wCombine,
  ``WLMI.Height.Origin.solve, ``WLMI.Height.Origin.localRun,
  ``WLMI.Height.Origin.paired, ``WLMI.Height.Origin.borrow,
  ``WLMI.Height.Ticket.dense, ``WLMI.Height.Ticket.factors,
  ``WLMI.Height.Test.safe_roundD, ``WLMI.Height.Test.safe_roundW,
  ``WLMI.Height.Test.roundD_ok, ``WLMI.Height.Test.roundW_ok,
  ``WLMI.PivotBits.eliminate_bound, ``WLMI.PivotBits.tall_prefix,
  ``WLMI.PivotBits.fallback, ``WLMI.PivotBits.masked,
  ``WLMI.PivotBits.Solver.deterministic_all, ``WLMI.PivotBits.Solver.certify,
  ``WLMI.PivotBits.Solver.audit, ``WLMI.PivotBits.Solver.review, ``WLMI.PivotBits.Solver.verdict,
  ``WLMI.PivotBits.Solver.pivot_bits, ``WLMI.PivotBits.Solver.scan_bits,
  ``WLMI.PivotBits.Solver.test_bits,
  ``WLMI.PivotBits.Near.rational, ``WLMI.PivotBits.Wide.rational,
  ``WLMI.PivotBits.Wide.heights, ``WLMI.PivotBits.Wide.menu_safe,
  ``WLMI.PivotBits.Near.sparse_phase, ``WLMI.PivotBits.Trees.partial_height,
  ``WLMI.PivotBits.Wide.undo_prefix, ``WLMI.PivotBits.Wide.undo_success,
  ``WLMI.FormulaBits.all_coefficients, ``WLMI.FormulaBits.validation,
  ``WLMI.ProductBits.generated_left, ``WLMI.ProductBits.generated_right,
  ``WLMI.ProductBits.validated, ``WLMI.ProductBits.Fixed.family]

set_option maxHeartbeats 16000000 in
open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for root in auditRoots do
    for a in (← collectAxioms root) do
      unless allowed.contains a do
        throwError "Unexpected axiom in {root}: {a}"
  logInfo m!"Checked the axiom dependencies of {auditRoots.length} declarations."

/- The partial meta programs generate proof terms during elaboration.
Check that no partial or unsafe definition from this distribution enters
the transitive dependencies of the resulting statement and proof. -/
set_option maxHeartbeats 16000000 in
open Lean in
run_cmd do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo := auditRoots
  while let x :: xs := todo do
    todo := xs
    if seen.contains x then continue
    seen := seen.insert x
    let c ← getConstInfo x
    if c.isPartial || c.isUnsafe then
      throwError "Unexpected partial or unsafe declaration: {x}"
    for y in c.getUsedConstantsAsSet do
      let some i := env.getModuleIdxFor? y | continue
      let m := env.header.modules[i.toNat]!.module
      if (`WLMI).isPrefixOf m || (`OAI).isPrefixOf m then
        todo := y :: todo
  logInfo m!"Checked {seen.toList.length} reachable WLMI/OAI declarations for partial or unsafe definitions."
