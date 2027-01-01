import FastLDMI.Audit.LayerSteps.Stop

namespace FastLDMI.Audit.LayerSteps
open LDMI Gliding Arbor ClosedCapsule
open scoped Matrix
noncomputable section

variable {V K A : Type} [DecidableEq V] [Field K] [DecidableEq K] {b : ℕ}

/-- Enter a layer or continue its local scan. Depth is a separate scalar register. -/
inductive Phase (V : Type) where
  | enter
  | scan : List V → Phase V

/-- Used only for the termination argument. -/
def Phase.rank : Phase V → ℕ
  | .enter => 0
  | .scan l => l.length + 1

variable (v : Axis V) (β : MM.Bank) (h : 0 < b)
    (owner : V → Option V) (E : Finset V)

/-- Remaining layers are represented by d. A positive-depth entry tests and
decrements d once. Only the empty pending list enters the next layer. -/
def run (d : ℕ) (phase : Phase V) (t : Stride.Board V K) (refs : List V) :
    Trace V K (Out V K) :=
  match phase with
  | .enter =>
    match d with
    | 0 => endLevel v β h t
    | k+1 =>
      let a := Call.schedule owner t.info E
      let order := perform v β h a
      let w := run k (.scan order.value) t refs
      let b' := Call.shift w.value.board
      let s := perform v β h b'
      ⟨⟨s.value,w.value.order,w.value.first⟩,
        basic [.load,.compare,.branch,.arithmetic,.store,.load,.load,.load,
          .load,.load,.load,.store,.store,.store,.store,.jump] ++ [.call a] ++
        basic [.jump,.store,.load,.load,.load,.load,.load,
          .load,.load,.load,.store,.store,.jump] ++ w.log ++
        basic [.jump,.store,.load,.load,.load,.load,.load,.store,.store,.jump] ++ [.call b'] ++
        basic [.jump,.store,.load,.load,.load,.allocate,.store,.store,.store,.jump]⟩
  | .scan [] =>
    let a := Call.shift t
    let y := perform v β h a
    let z := run d .enter y.value refs
    ⟨z.value,
      basic [.tag,.branch,.load,.load,.load,.load,.jump] ++ [.call a] ++
      basic [.store,.load,.load,.load,.jump] ++ z.log ++ basic [.jump,.store,.jump]⟩

  | .scan (i::tail) =>
    match refs,t.info.nodes i with
    | r::rs,.fork l f x c =>
      let a := Call.fall t i r l f ⟨x,c⟩
      let y := perform v β h a
      let z := run d (.scan tail) y.value.1 rs
      let j := Call.rejoin z.value.board z.value.order y.value.2
      let w := perform v β h j
      ⟨⟨w.value.1,w.value.2,z.value.first⟩,
        basic [.tag,.branch,.load,.tag,.branch,.load,.load,.fetch,.tag,.branch,
          .load,.load,.load,.load,.load] ++
        basic [.allocate,.store,.store,.load,.load,.load,.load,.store,.store,.jump] ++ [.call a] ++
        basic [.jump,.store,.load,.load,.load,.load,.load,
          .load,.load,.load,.store,.store,.jump] ++ z.log ++
        basic [.jump,.store,.load,.load,.load,.load,.load,.load,.store,.jump] ++ [.call j] ++
        basic [.jump,.store,.load,.load,.load,.load,.load,.allocate,.store,.store,.store,.jump]⟩
    | _,_ =>
      ⟨⟨t,v.indices,.pass⟩,
        basic [.tag,.branch,.load,.tag,.branch,.load,.load,.fetch,.tag,.branch,
          .load,.literal,.allocate,.store,.store,.store,.jump]⟩
termination_by (d,phase.rank)
decreasing_by
  all_goals
    first
    | apply Prod.Lex.left; exact Nat.lt_succ_self _
    | apply Prod.Lex.right; simp [Phase.rank]

end
end FastLDMI.Audit.LayerSteps
