import FastLDMI.Execution.Chronology

/-! # Actual calls and exact divisions in a complete execution -/

namespace FastLDMI.Runs
open LDMI Operational Operational.Transcript Reduction.Physical Scaling.DigitSteps
noncomputable section
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 350000

variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {a : IntegerAlgorithm} {test : ZeroOracle z} {J : IntegerInput n x y K}
    {s : LDMI.Result n x y} {l : RunLog a test n x y}

/-- The clock has a single first invocation and the remaining invocations
are counted exactly by the number of actual refinements. -/
theorem invoice (h : IsSkew J) (r : Runs a test J s l) :
    ∃ u : ℕ, l.tape.filterMap initial = [u] ∧
      (l.tape.filterMap later).length ≤ Scaling.horizon (64 * dim n x y) (maxWeight J) ∧
      l.cost = l.setup.length + (l.tape.filterMap reduction).length +
        (l.tape.filterMap primitive).length + u + (l.tape.filterMap later).sum := by
  obtain ⟨k,b,e⟩ := r.order h
  obtain ⟨f,g⟩ := counts l.tape
  rw [e] at f g
  have p : (l.tape.filterMap initial).length = 1 := by
    simp [f,(rounds_count k).1]
  have q : (l.tape.filterMap later).length = k := by
    simp [g,(rounds_count k).2]
  obtain ⟨u,j⟩ := List.length_eq_one_iff.mp p
  refine ⟨u,j,q.trans_le b,?_⟩
  simp [charge,j,Nat.add_assoc]

theorem exact_division (h : IsSkew J) (r : Runs a test J s l) {b : ℤ}
    (op : Whole.Event.scaling (.unit (.half b)) ∈ l.tape) :
    0 < b ∧ b.natAbs ≤ 2^15 * (64 * dim n x y)^3 * (maxWeight J + 1) ∧
    b = b/2 + b/2 := by
  have h₀ : 0 < 64 * dim n x y := Nat.mul_pos (by decide) (dim_pos n x y)
  obtain ⟨k,hk,e⟩ := r.order h
  have i : Event.half b ∈ Whole.highlights l.tape :=
    List.mem_filterMap.mpr ⟨_,op,rfl⟩
  rw [e] at i
  obtain ⟨j,t,rfl⟩ := halves_rounds (k:=k) (a:=b) (by simpa using i)
  exact ⟨Scaling.Driver.power_pos _,Scaling.Driver.Shield.power_width h₀ (Nat.le_trans t hk),
    by rw [Scaling.Driver.power_half,Scaling.Driver.power_next]⟩

end
end FastLDMI.Runs

