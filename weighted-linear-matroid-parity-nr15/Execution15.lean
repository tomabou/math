import NR15

/-!
# Exact cost of the weighted parity program

The order routine groups the columns by pair. After searching this table,
the program writes one membership bit for each original pair when the row
count is positive. The theorem records the cost of all three stages.
-/
set_option autoImplicit false
noncomputable section
namespace NR15
open NR53 NR53.Paired Finset Matrix

/-- A single program works at every input size. The order routine takes
`a` operations and the search takes `s`, leaving a read surcharge of `q`.
Each of the `m` output cells takes a read, its surcharge, a write and two
loop operations. The constant eight includes setup and the first test.
When there are no rows, the empty selection uses the default false array. -/
theorem weighted_parity_execution (F : Type) [Field F] [DecidableEq F]
    (ε : ℝ) (pos : 0 < ε) :
  ∃ (order : Code F (Data F) (Input F)) (search : Flow F (Input F) (Mem Bool))
    (B C d : ℕ), 0 < C ∧
    (∀ x, (order.run x).1 = arrange x ∧
      (order.run x).2 ≤ B * cells x.1.rows x.1.pairs) ∧
    let program := Flow.seq (.core order) (Flow.materialize search)
    ∀ (r p n : ℕ) (A : Matrix (Fin r) (Fin n) F) (w : Fin p → ℤ)
      (π : Fin p × Bool ≃ Fin n) (W : ℕ), (∀ i, (w i).natAbs ≤ W) →
    let x := data A w π
    let base := order.run x
    let task := search.run 0 base.1
    let a := base.2
    let s := task.ticks
    let m := if 0 < r then p else 0
    let q := task.extra
    ∃! result : Mem Bool × ℕ,
      program.Returns x result.1 result.2 ∧
      program.Audited 0 x ∧
      result.1 = tab false m task.val ∧
      result.2 = a + s + 8 + m * (q + 4) ∧
      let J := univ.filter (fun i : Fin p => result.1 i.val)
      let columns (K : Finset (Fin p)) :=
        A.submatrix id (fun j : ↥K × Bool => π (j.1.val, j.2))
      (columns J).rank = 2 * J.card ∧
      (∀ K : Finset (Fin p), (columns K).rank = 2 * K.card →
        ∑ i ∈ K, w i ≤ ∑ i ∈ J, w i) ∧
      (∀ i : ℕ, p ≤ i → result.1 i = false) ∧
      if r = 0 ∨ n = 0 then
        result.2 ≤ C ∧ J = ∅ ∧ result.1 = (fun _ => false)
      else
        (result.2 : ℝ) ≤ (C : ℝ) * (n : ℝ) * (r : ℝ) ^ ((3 : ℝ)/2 + ε) *
          (logFactor (n + r) : ℝ)^d * (logFactor W : ℝ) := by
  obtain ⟨passes,_⟩ := Boot.improve
    ((Spine.middle_band (Route.constructed F)).lift (high_supply F)) pos
  obtain ⟨search,C,d,hC,u⟩ := (passes.solve pos).publish pos
  obtain ⟨B,order,ready⟩ := charged_arrange F
  refine ⟨order,search,B,C+4*B,d,by omega,ready,?_⟩
  intro program r p n A w π W hw x base task a s m q
  obtain ⟨y,t,e,v,fee,output⟩ := u (arrange x) W (input_bound A w π hw)
  have run := arranged_run order (Flow.materialize search) x (ready x).1 e
  obtain ⟨rank,best⟩ := input_correct A w π y v
  have final := within_start (r:=r) (p:=p) pos fee (ready x).2
  refine ⟨(y,(order.run x).2+t),⟨run,run.audited,?_,?_,rank,best,?_,?_⟩,
    fun _ l => Prod.ext (Flow.unique l.1 run).1 (Flow.unique l.1 run).2⟩
  · unfold task base
    rw [(ready x).1]
    exact output
  · have time := e.2.2.symm
    rw [Flow.materialize_run] at time
    unfold a s q task base
    rw [(ready x).1, time, Nat.add_assoc, Nat.add_assoc]
    rfl
  change y = tab false (if 0 < r then p else 0) _ at output
  · intro i hi
    change y i = false
    rw [output]
    simp [tab, show ¬ i < (if 0 < r then p else 0) by split <;> omega]
  have size := pair_count π
  unfold Within at final
  by_cases zero : r = 0 ∨ n = 0
  · rw [ite_eq_left zero]
    rw [ite_eq_left (show r = 0 ∨ p = 0 by omega)] at final
    have empty : y = (fun _ => false) := by
      change y = tab false (if 0 < r then p else 0) _ at output
      rw [output, show (if 0 < r then p else 0) = 0 by split <;> omega]
      funext i
      simp [tab]
    exact ⟨final, by simp [empty], empty⟩
  rw [ite_eq_right zero]
  rw [ite_eq_right (show ¬ (r = 0 ∨ p = 0) by omega),Digit.exponent_eq] at final
  simpa only [size,Nat.cast_mul,Nat.cast_ofNat] using final

/-- The exact execution theorem implies the full public statement. -/
theorem execution_goal (F : Type) [Field F] [DecidableEq F] (ε : ℝ) (pos : 0 < ε) :
    Goal F ε := by
  obtain ⟨order,search,_,C,d,hC,_,spec⟩ := weighted_parity_execution F ε pos
  refine ⟨.seq (.core order) (Flow.materialize search),C,d,hC,?_⟩
  intro r p n A w π W hw
  obtain ⟨result,⟨run,audit,_,_,rest⟩,_⟩ := spec r p n A w π W hw
  exact ⟨result,⟨run,audit,rest⟩,
    fun _ l => Prod.ext (Flow.unique l.1 run).1 (Flow.unique l.1 run).2⟩

end NR15

#print axioms NR15.weighted_parity_execution
#print axioms NR15.execution_goal
