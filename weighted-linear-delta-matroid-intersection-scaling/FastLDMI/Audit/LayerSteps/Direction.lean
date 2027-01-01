import FastLDMI.Audit.LayerSteps.Counter

namespace FastLDMI.Audit.LayerSteps
open LDMI Gliding Arbor ClosedCapsule
open scoped Matrix
noncomputable section

variable {V K A : Type} [DecidableEq V] [Field K] [DecidableEq K] {b : ℕ}

variable (v : Axis V) (β : MM.Bank) (h : 0 < b)
    (owner : V → Option V) (E : Finset V)


/-- Halt the final stream and rebuild the external matrix. The packed side
shares its tapes. Fields of the new store are references. -/
def expose (u : Out V K) : Trace V K (View V K) :=
  let y := halt v β h u.board.stream
  let p := Call.external u.board.info.m y.value.main
  let z := perform v β h p
  let a := packSide u.first y.value.tape
  ⟨⟨u.board.info.atB z.value,y.value.main,u.order,a.value⟩,
    basic [.load,.load,.load,.load,.load,.load,.jump] ++ y.log ++
    basic [.jump,.store,.load,.load,.load,.load,.load,.load,.load,.store,.jump] ++ [.call p] ++
    basic a.events ++
    basic [.jump,.store,.load,.load,.load,.allocate,.store,.store,.store,.load,
      .load,.allocate,.store,.store,.store,.store,.jump]⟩

theorem expose_exact (u : Out V K) :
    Exact v β h (expose v β h u) (ClosedCapsule.dispatch v β h u) := by
  obtain ⟨eqn,cost⟩ := halt_exact v β h u.board.stream
  unfold expose ClosedCapsule.dispatch
  simp only [Exact,units_append,units_basic,units_call,perform,eqn,cost,
    List.length_cons,List.length_nil]
  exact ⟨trivial,by omega⟩

/-- Begin with d and the stored axis order. -/
def execute (d : ℕ) (x : Store V K) : Trace V K (View V K) :=
  let a := Call.load x
  let y := perform v β h a
  let w := run v β h owner E d .enter y.value v.indices
  let z := expose v β h w.value
  ⟨z.value,
    basic [.load,.load,.store,.store,.load,.load,.store,.jump] ++ [.call a] ++
    basic [.jump,.store,.load,.load,.load,.load,.load,.load,
      .load,.load,.load,.store,.store,.jump] ++ w.log ++
    basic [.jump,.store,.load,.load,.load,.load,.load,.load,.store,.store,.jump] ++ z.log ++
    basic [.jump,.store,.load,.load,.store,.load,.jump]⟩

theorem execute_exact (d : ℕ) (x : Store V K) :
    Exact v β h (execute v β h owner E d x) (ClosedCapsule.direction v β h owner E d x) := by
  obtain ⟨eqn,cost⟩ := run_exact v β h owner E d (Layering.load v x).value v.indices
  obtain ⟨ez,cz⟩ := expose_exact v β h
    (ClosedCapsule.build v β h owner E d (Layering.load v x).value v.indices).value
  unfold execute ClosedCapsule.direction
  simp only [Exact,units_append,units_basic,units_call,perform,eqn,cost,ez,cz,
    List.length_cons,List.length_nil]
  exact ⟨trivial,by omega⟩

theorem direction (d : ℕ) (x : Store V K) :
    measured v β h (execute v β h owner E d x) =
      ClosedCapsule.direction v β h owner E d x :=
  Exact.eq v β h (execute_exact v β h owner E d x)

theorem orient (d : ℕ) (x : Store V K) :
    interpret (view v β h) (measured v β h (execute v β h owner E d x)) =
      Layering.orient v β h owner E d x := by
  rw [direction,ClosedCapsule.direction_eq]

end
end FastLDMI.Audit.LayerSteps
