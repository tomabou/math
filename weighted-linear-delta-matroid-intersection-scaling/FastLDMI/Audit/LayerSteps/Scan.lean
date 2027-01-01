import FastLDMI.Audit.LayerSteps.Run

namespace FastLDMI.Audit.LayerSteps
open LDMI Gliding Arbor ClosedCapsule
open scoped Matrix
noncomputable section

variable {V K A : Type} [DecidableEq V] [Field K] [DecidableEq K] {b : ℕ}

variable (v : Axis V) (β : MM.Bank) (h : 0 < b)
    (owner : V → Option V) (E : Finset V)


theorem scan_exact (d : ℕ)
    (next : ∀ (t : Stride.Board V K) (refs : List V),
      Exact v β h (run v β h owner E d .enter t refs)
        (ClosedCapsule.build v β h owner E d t refs))
    (todo : List V) (t : Stride.Board V K) (refs : List V) :
    Exact v β h (run v β h owner E d (.scan todo) t refs)
      (ClosedCapsule.walk v β h (ClosedCapsule.build v β h owner E d) todo t refs) := by
  induction todo generalizing t refs with
  | nil =>
    obtain ⟨eqn,cost⟩ := next (Layering.shift v β h t).value refs
    rw [run,ClosedCapsule.walk]
    simp only [ClosedCapsule.switch,Exact,units_append,units_basic,units_call,perform,
      eqn,cost,List.length_cons,List.length_nil]
    exact ⟨trivial,by omega⟩
  | cons i tail ih =>
    rw [run.eq_def,ClosedCapsule.walk]
    dsimp only
    cases refs with
    | nil =>
      cases t.info.nodes i <;> simp only [Exact,units_basic,true_and] <;> rfl
    | cons r rs =>
      cases t.info.nodes i with
      | point => simp only [Exact,units_basic,true_and] <;> rfl
      | pair => simp only [Exact,units_basic,true_and] <;> rfl
      | fork l f x c =>
        obtain ⟨eqn,cost⟩ := ih (Stride.fall v t i r l f ⟨x,c⟩).value.1 rs
        simp only [ClosedCapsule.descend,Exact,units_append,units_basic,units_call,perform,
          eqn,cost,List.length_cons,List.length_nil]
        exact ⟨trivial,by omega⟩

end
end FastLDMI.Audit.LayerSteps
