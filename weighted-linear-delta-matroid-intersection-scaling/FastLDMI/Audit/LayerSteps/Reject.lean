import FastLDMI.Audit.LayerSteps.Run

namespace FastLDMI.Audit.LayerSteps
open LDMI Gliding Arbor ClosedCapsule
open scoped Matrix
noncomputable section

variable {V K A : Type} [DecidableEq V] [Field K] [DecidableEq K] {b : ℕ}

variable (v : Axis V) (β : MM.Bank) (h : 0 < b)
    (owner : V → Option V) (E : Finset V)


/-- Rejection of a pending node takes the same seventeen primitive operations
at all depths. No component call or invocation of a lower layer is issued. -/
theorem reject (d : ℕ) (i : V) (tail : List V) (t : Stride.Board V K) (refs : List V)
    (bad : ∀ r rs l f a c, refs = r :: rs → t.info.nodes i = .fork l f a c → False) :
    let q := run v β h owner E d (.scan (i :: tail)) t refs
    q.value = ⟨t,v.indices,.pass⟩ ∧ units v β h q.log = 17 ∧
      ∀ e ∈ q.log, ∃ u, e = .step u := by
  have localSteps (l : List Steps.Event) (e : Instruction V K) (m : e ∈ basic l) :
      ∃ u, e = .step u := by
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
    exact ⟨_,rfl⟩
  rw [run.eq_def]
  dsimp only
  cases refs with
  | nil =>
    cases t.info.nodes i <;> exact ⟨rfl,(units_basic v β h _).trans rfl,localSteps _⟩
  | cons r rs =>
    cases eqn : t.info.nodes i with
    | point => exact ⟨rfl,(units_basic v β h _).trans rfl,localSteps _⟩
    | pair => exact ⟨rfl,(units_basic v β h _).trans rfl,localSteps _⟩
    | fork l f a c => exact (bad r rs l f a c rfl eqn).elim

end
end FastLDMI.Audit.LayerSteps
