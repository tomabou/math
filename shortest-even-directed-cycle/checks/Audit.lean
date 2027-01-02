import SEDC
import Lean.Util.CollectAxioms

/-!
# Independent reading of the theorem

This file is downstream of the main theorem. It checks the opcode and
program shapes, the separation of the interpreter from the specification
and accounting, and the actual use of the existing common-center search.
It restates the result using only raw arrays, vertex lists, one execution
trace, and the bit length of the dense input. Run via scripts/verify.sh.
-/

set_option autoImplicit false

section
open Lean

-- The opcode and program shape checks follow weighted-edmonds/checks/Audit.lean.
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let some (.inductInfo op) := env.find? ``Cost.Op | throwError "missing opcode type"
  unless op.ctors.length == 28 do throwError "unexpected opcode count"
  for ctor in op.ctors do
    let some (.ctorInfo c) := env.find? ctor | throwError "missing opcode {ctor}"
    unless c.numFields == 0 && c.numParams == 0 && c.type.isConstOf ``Cost.Op do
      throwError "opcode {ctor} contains data"
  let some (.inductInfo prog) := env.find? ``Cost.Prog | throwError "missing program type"
  unless prog.ctors.length == 6 do throwError "unexpected program constructors"
  for ctor in prog.ctors do
    let some (.ctorInfo c) := env.find? ctor | throwError "missing program constructor {ctor}"
    let mut ty := c.type
    for _ in [:c.numFields] do
      let .forallE _ dom body _ := ty | throwError "bad program field {ctor}"
      unless dom.isConstOf ``Cost.Op || dom.isConstOf ``Cost.Prog do
        throwError "unexpected program data in {ctor}"
      ty := body
    unless ty.isConstOf ``Cost.Prog do throwError "bad program result {ctor}"
  logInfo "Programs contain only subprograms and 28 nullary opcodes."
  for target in [``Cost.Trace.execute, ``Cost.Trace.Event.result, ``SEDC.graphInput] do
    let (_, st) := ((CollectAxioms.collect target).run env).run {}
    for excluded in [``Cost.Op.steps, ``Cost.Prog.run, ``Cost.Result, ``Cost.Result.time,
        ``Cost.Result.peak, ``Cost.Val.height, ``Cost.Trace.Event.height, ``Cost.nb, ``Cost.ib,
        ``WeightedEdmonds.scalarBits, ``SEDC.Solves, ``SEDC.EvenCycle, ``SEDC.shortestLength,
        ``SEDC.recover, ``SEDC.F, ``SEDC.graphWeight] do
      if st.visited.contains excluded then throwError "{target} depends on {excluded}"
    logInfo m!"{target} is independent of the solution and resource specifications."
  let (_, st) := ((CollectAxioms.collect ``SEDC.shortest_even_directed_cycle).run env).run {}
  for required in [``WSlope.Global.canonical_centers,
      ``WeightedCube.Carrier.Plan.Assignment.Partition.requested,
      ``UValueSearch.chooseSetting, ``Fast.all_clocks,
      ``UFast.make_digit, ``UFast.make_cut, ``UCost.RCost.Protocol.execute,
      ``UCost.Mat.mul, ``UCost.Mat.det, ``UCost.Mat.inv, ``UCost.Elim.run,
      ``Cost.Trace.aligned, ``Cost.Trace.execute_safe, ``Cost.Trace.exact_run,
      ``SEDC.Chart.eq_everywhere, ``SEDC.Chart.present, ``SEDC.Initial.start,
      ``SEDC.Compute.reload, ``SEDC.Compute.uniformHeight, ``SEDC.Compute.lane_bound,
      ``SEDC.BinarySimulation.compile_simulates, ``SEDC.recover_solves,
      ``SEDC.min_eq_length, ``SEDC.cost_of_length, ``SEDC.CycleList.evenCycle] do
    unless st.visited.contains required do throwError "missing proof dependency {required}"
  for ax in st.axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
  logInfo "The proof uses the common-center, matrix, search, scaling and trace results."

end

noncomputable section
namespace SEDCAudit

open Cost

/-- Independently specified dense Boolean encoding. -/
def matrix {n : ℕ} (G : Fin n → Fin n → Bool) : Val ℚ :=
  .vec n fun i => .vec n fun j => .nat (if G i j = true then 1 else 0)

theorem matrix_eq {n : ℕ} (G : Fin n → Fin n → Bool) :
    matrix G = SEDC.graphVal G := by
  unfold matrix SEDC.graphVal
  apply congrArg (Val.vec n)
  funext i
  apply congrArg (Val.vec n)
  funext j
  by_cases h : G i j = true <;> simp [Val.flag,h]

def B (n : ℕ) := Nat.log 2 n + 1
def Q (r : ℚ) := B r.num.natAbs + 1 + B r.den

/-- The directed wraparound successor is used also at the last vertex. -/
def cycle {n : ℕ} (G : Fin n → Fin n → Bool) (l : List (Fin n)) : Prop :=
  2 ≤ l.length ∧ Even l.length ∧ l.Nodup ∧
    ∀ i (hi : i < l.length),
      G l[i] (l[(i+1) % l.length]'(Nat.mod_lt _ (i.zero_le.trans_lt hi))) = true

/-- A statement without permutations, coefficient supports or an optimal-length function. -/
theorem vertex_lists :
    ∃ (p : Prog) (c : ℕ), ∀ (n : ℕ) (G : Fin n → Fin n → Bool),
      let r := Trace.execute p (.pair (.nat n) (matrix G))
      let L := B n + n*n
      ∃ H : Fin n → Fin n → Bool,
        r.out = matrix H ∧
        (r.out = matrix (fun _ _ : Fin n => false) ↔ ¬∃ l, cycle G l) ∧
        (((¬∃ l, cycle G l) ∧ H = fun _ _ => false) ∨
          ∃ l, cycle G l ∧ (∀ l', cycle G l' → l.length ≤ l'.length) ∧
            ∀ a b : Fin n, H a b = true ↔
              ∃ (i : ℕ) (hi : i < l.length), l[i] = a ∧
                (l[(i+1) % l.length]'(Nat.mod_lt _ (i.zero_le.trans_lt hi))) = b) ∧
        r.events.length ≤ (n+2)^c ∧ r.Safe ∧
        r.out.height Q ≤ (L+2)^c ∧
        ∀ e ∈ r.events, e.arg.height Q ≤ (L+2)^c ∧ e.result.height Q ≤ (L+2)^c := by
  obtain ⟨p,c,h⟩ := SEDC.shortest_even_directed_cycle
  refine ⟨p,c,?_⟩
  intro n G
  obtain ⟨H,ho,hs,hzero,ht,hsafe,_,hm,hb,he⟩ := h n G
  rw [matrix_eq G]
  refine ⟨H,ho.trans (matrix_eq H).symm,?_,hs.sequence,ht,hsafe,hb.trans hm,fun e hw =>
    ⟨(he e hw).1.trans hm,(he e hw).2.trans hm⟩⟩
  rw [matrix_eq]
  exact hzero

#print axioms vertex_lists

/- Edge cases stated independently of the weight computation. -/

open SEDC

theorem at_most_one {n : ℕ} (hn : n ≤ 1) (G : Graph n) :
    Solves G (emptyGraph n) := by
  refine Or.inl ⟨?_,rfl⟩
  rintro ⟨σ,hσ⟩
  have h := hσ.bounds
  omega

theorem two_arcs {n : ℕ} (G : Graph n) (a b : Fin n) (hab : a ≠ b)
    (h₁ : G a b = true) (h₂ : G b a = true) : shortestLength G = 2 := by
  have h : CycleList G [a,b] := by
    refine ⟨by simp, ⟨1,rfl⟩, by simp [hab], ?_⟩
    intro i hi
    have hi' : i = 0 ∨ i = 1 := by simp only [List.length_cons,List.length_nil] at hi; omega
    rcases hi' with rfl | rfl
    · exact h₁
    · simpa using h₂
  have hu := (shortestLength_le h.evenCycle).trans_eq h.length_eq
  change shortestLength G ≤ 2 at hu
  obtain ⟨σ,hσ,he⟩ := exists_shortestCycle
    (hu.trans_lt (Nat.lt_succ_of_le (h.length_eq.ge.trans h.evenCycle.bounds.2)))
  exact le_antisymm hu (hσ.bounds.1.trans he.le)

private theorem at_least_four {n : ℕ} {G : Graph n} {l : List (Fin n)}
    (hl : CycleList G l) (h : ∀ a b, G a b = true → G b a ≠ true) : 4 ≤ l.length := by
  have h₂ : l.length ≠ 2 := by
    intro h₂
    obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp h₂
    apply h a b
    · simpa using hl.2.2.2 0 (by simp)
    · simpa using hl.2.2.2 1 (by simp)
  obtain ⟨m,hm⟩ := hl.2.1
  have := hl.1
  omega

/-- A triangle admits an even walk around it twice. -/
def triangle : Graph 3 := fun a b => decide (b.val = (a.val+1) % 3)

theorem triangle_absent : Solves triangle (emptyGraph 3) := by
  refine Or.inl ⟨?_,rfl⟩
  rintro ⟨σ,h⟩
  obtain ⟨l,hl,_,hlen⟩ := h.exists_list
  have := at_least_four hl (by decide)
  have := h.bounds
  omega

/-- Left diagram of the Japanese guide. Two triangles have just vertex zero in common. -/
def touching : Graph 5 := fun a b =>
  decide ((a = 0 ∧ (b = 1 ∨ b = 3)) ∨ (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 4) ∨
    ((a = 2 ∨ a = 4) ∧ b = 0))

theorem touching_absent : Solves touching (emptyGraph 5) := by
  refine Or.inl ⟨?_,rfl⟩
  rintro ⟨σ,h⟩
  obtain ⟨l,hl,_,hlen⟩ := h.exists_list
  have h4 : l.length = 4 := by
    have := at_least_four hl (by decide)
    have := h.bounds
    obtain ⟨k,hk⟩ := hl.2.1
    omega
  obtain ⟨a,b,c,d,rfl⟩ := List.length_eq_four.mp h4
  have no : ∀ i j k u, touching i j = true → touching j k = true →
      touching k u = true → touching u i ≠ true := by decide
  apply no a b c d
  · simpa using hl.2.2.2 0 (by simp)
  · simpa using hl.2.2.2 1 (by simp)
  · simpa using hl.2.2.2 2 (by simp)
  · simpa using hl.2.2.2 3 (by simp)

/-- Right diagram. The chord creates a shorter, odd cycle. -/
def perimeter : Graph 4 := fun a b => decide (b.val = (a.val+1) % 4)
def chorded : Graph 4 := fun a b => perimeter a b || decide (a = 2 ∧ b = 0)

theorem chorded_answer {H : Graph 4} (h : Solves chorded H) : H = perimeter := by
  have hw : CycleList chorded [0,1,2,3] := by
    refine ⟨by decide, ⟨2,rfl⟩, by decide, ?_⟩
    intro i hi
    change i < 4 at hi
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl <;> simp [chorded,perimeter]
  rcases h with ⟨hne,_⟩ | ⟨σ,hσ,_,rfl⟩
  · exact False.elim (hne ⟨_,hw.evenCycle⟩)
  obtain ⟨l,hl,rfl,hlen⟩ := hσ.exists_list
  have h4 : l.length = 4 :=
    le_antisymm (hlen.le.trans hσ.bounds.2) (at_least_four hl (by decide))
  obtain ⟨a,b,c,d,rfl⟩ := List.length_eq_four.mp h4
  have he : ∀ i j k u, chorded i j = true → chorded j k = true →
      chorded k u = true → chorded u i = true →
      ∀ x y, cycleEdges [i,j,k,u].formPerm x y = perimeter x y := by decide
  exact funext fun x => funext fun y => he a b c d (by simpa using hl.2.2.2 0 (by simp))
    (by simpa using hl.2.2.2 1 (by simp)) (by simpa using hl.2.2.2 2 (by simp))
    (by simpa using hl.2.2.2 3 (by simp)) x y

/-- The charged trace distinguishes lookup, a scalar operation, and a
guarded inverse. These counts follow by evaluating the event constructors. -/
example (x : Val ℚ) : (Trace.execute (.atom .get) x).events.length = 6 := rfl
example (x : Val ℚ) : (Trace.execute (.atom .addK) x).events.length = 3 := rfl
example (x : Val ℚ) : (Trace.execute (.atom .invK) x).events.length = 3 := rfl

end SEDCAudit
end
