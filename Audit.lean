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

#check WLMI.uniform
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

/- The command fails the check if an additional axiom appears in the main proof. -/
open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for a in (← collectAxioms ``WLMI.uniform) do
    unless allowed.contains a do
      throwError "Unexpected axiom in WLMI.uniform: {a}"

/- The partial meta programs generate proof terms during elaboration.
Check that no partial or unsafe definition from this distribution enters
the transitive dependencies of the resulting statement and proof. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo := [``WLMI.uniform]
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
