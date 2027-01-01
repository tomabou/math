import USimInit

/-! # Simulation theorem for uniform auxiliary computations

Structural induction on the auxiliary job compares only executed
continuations. Arithmetic gates are simulated by coefficient arithmetic
and compression. A branch is taken only after the corresponding base-field
zero test. Thus the controller needs no access to elements of F(t).
-/

set_option autoImplicit false
namespace SymbolicRank.Uniform.Checks

variable {F α : Type} [Field F] [Height F] [DecidableEq F] [DecidableEq (Aux F)]
    {b c : ℕ} {s : Tape F} {virt : Tape (Aux F)}
    {p : Job α} {buf : Array (Representation b)} {P : Tape (Aux F) → α → Prop}

/-- Match the return value and bound the cost by the length of the
actual virtual execution times the per-step simulation overhead. -/
theorem simulate_exact (sim : Sim s buf virt) (safe : (p.run virt).safe)
    (peak : (p.run virt).peak ≤ b) (flat : ∀ z : F, ht z = 0) :
    Checks s (Job.simulate p buf) ((p.run virt).cost * (auxFee b+100)) 0
      (fun _ x => x = (p.run virt).val) := by
  induction p generalizing s buf virt with
  | ret x =>
    rw [Job.simulate,Job.run]
    exact .done rfl
  | gate op a d k ih =>
    simp only [Job.run,Outcome.before] at safe peak ⊢
    obtain ⟨⟨va,vd,nz⟩,tail⟩ := safe
    obtain ⟨small,rest⟩ := max_le_iff.mp peak
    let z := op.eval (virt.read a) (virt.read d)
    let cost := ((k virt.next).run (virt.push z)).cost * (auxFee b+100)
    rw [Job.simulate]
    refine (readSim sim va).bind' (Sim.gate_budget _ b) le_rfl ?_
    intro t st x hx
    refine (readSim (sim.use st) vd).bind' (d := auxFee b + (4 + cost)) le_rfl le_rfl ?_
    intro u tu y hy
    refine (auxGate op (hx.use tu) hy nz small flat).bind' (d := 4 + cost) le_rfl le_rfl ?_
    intro w uw result rep
    refine (visit w 0).bind' (d := cost) le_rfl le_rfl ?_
    intro q wq _ _
    rw [sim.next]
    have saved := (sim.use (st.trans (tu.trans uw))).push rep
    exact ih virt.next (saved.use wq) tail rest
  | test a k ih =>
    simp only [Job.run,Outcome.before] at safe peak ⊢
    obtain ⟨valid,tail⟩ := safe
    let ans := decide (virt.read a = 0)
    let cost := ((k ans).run virt).cost * (auxFee b+100)
    rw [Job.simulate]
    refine (readSim sim valid).bind' (Sim.test_budget _ b) le_rfl ?_
    intro t st x hx
    refine (auxTest hx flat).bind' (d := 4 + cost) le_rfl le_rfl ?_
    intro u tu flag eq
    refine (visit u 0).bind' (d := cost) le_rfl le_rfl ?_
    intro w uw _ _
    have same : flag = decide (virt.read a = 0) := by
      cases flag <;> simp at eq <;> simp [eq]
    rw [same]
    exact ih ans (sim.use (st.trans (tu.trans uw))) tail (max_le_iff.mp peak).2
  | advance k ih =>
    simp only [Job.run,Outcome.before] at safe peak ⊢
    rw [Job.simulate]
    refine (visit s 0).bind' (Sim.visit_budget _ b) le_rfl ?_
    intro t st _ _
    exact ih () (sim.use st) safe.2 (max_le_iff.mp peak).2

theorem simulate (sim : Sim s buf virt) (h : Checks virt p c b P)
    (flat : ∀ z : F, ht z = 0) :
    Checks s (Job.simulate p buf) (c * (auxFee b+100)) 0
      (fun _ x => x = (p.run virt).val) :=
  (simulate_exact sim h.safe h.peak flat).mono (Nat.mul_le_mul_right _ h.cost) le_rfl

/-- A complete run starting from base constants followed by t. -/
theorem runAux (s : Tape F) (hb : 1 ≤ b)
    (h : Checks ((⟨s.data.map (constants F)⟩ : Tape (Aux F)).push (auxGen F)) p c b P)
    (flat : ∀ z : F, ht z = 0) :
    Checks s (Job.runAux b s.data.size p)
      (100 * (s.data.size+1) + c * (auxFee b+100)) 0
      (fun _ x => P (p.run ((⟨s.data.map (constants F)⟩ : Tape (Aux F)).push (auxGen F))).tape x) := by
  unfold Job.runAux
  refine (initSim s hb).bind' (d := c * (auxFee b+100)) le_rfl le_rfl ?_
  intro t _ _ sim
  refine (simulate sim h flat).map ?_
  rintro _ _ _ rfl
  exact h.post

end SymbolicRank.Uniform.Checks
