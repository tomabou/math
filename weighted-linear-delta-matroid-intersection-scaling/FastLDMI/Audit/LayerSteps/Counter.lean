import FastLDMI.Audit.LayerSteps.Scan

namespace FastLDMI.Audit.LayerSteps
open LDMI Gliding Arbor ClosedCapsule
open scoped Matrix
noncomputable section

variable {V K A : Type} [DecidableEq V] [Field K] [DecidableEq K] {b : ℕ}

variable (v : Axis V) (β : MM.Bank) (h : 0 < b)
    (owner : V → Option V) (E : Finset V)


/-- The equality covers every depth and both forms of early return,
including references or node tags that cannot support a descent. -/
theorem run_exact (d : ℕ) (t : Stride.Board V K) (refs : List V) :
    Exact v β h (run v β h owner E d .enter t refs)
      (ClosedCapsule.build v β h owner E d t refs) := by
  induction d generalizing t refs with
  | zero =>
    rw [run,ClosedCapsule.build]
    exact endLevel_exact v β h t refs
  | succ d ih =>
    obtain ⟨eqn,cost⟩ := scan_exact v β h owner E d ih
      (Layering.schedule v owner t.info E).value t refs
    rw [run,ClosedCapsule.build]
    simp only [ClosedCapsule.layer,Exact,units_append,units_basic,units_call,perform,
      eqn,cost,List.length_cons,List.length_nil]
    exact ⟨trivial,by omega⟩

theorem build (d : ℕ) (t : Stride.Board V K) (refs : List V) :
    measured v β h (run v β h owner E d .enter t refs) =
      ClosedCapsule.build v β h owner E d t refs :=
  Exact.eq v β h (run_exact v β h owner E d t refs)

end
end FastLDMI.Audit.LayerSteps
