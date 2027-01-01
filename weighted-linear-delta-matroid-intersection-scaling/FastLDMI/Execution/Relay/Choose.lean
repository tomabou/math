import FastLDMI.Execution.Relay.Pass
import FastLDMI.Execution.Relay.Quotient

/-! # Reconciling the three passes with the actual decision builder -/

namespace FastLDMI.Gliding.Columns
open DTree MM Motion Star Scan Polar Bundle Arbor
noncomputable section
set_option maxHeartbeats 210000
set_option synthInstance.maxSize 2100
set_option maxRecDepth 2800

variable {V K : Type} [Field K] (d : Desk (H V) K) (e : Gliding.Bank (H V) K)
    {z : K → Bool}

def readCoefficient (z : K → Bool) (i : V) : Result K :=
  let a := readOwner d e i
  let k := d.kind a.value
  let check : List (Touch V) := a.log ++ [.kind a.value,.test,.branch]
  if k = .full then
    let u := measure d e z (.inl i)
    let feed : List (Touch V) := [.load,.load,.load,.call,.save,.load,.ret]
    ⟨u.value,u.cost + (check ++ feed).length⟩
  else
    let finish : List (Touch V) := [.load,.ret]
    ⟨0,(check ++ finish).length⟩

theorem coefficient_eq (h : ∀ x, z x = true ↔ x = 0) (i : V) :
    readCoefficient d e z i = Relay.coefficient d e i := by
  simp only [readCoefficient,owner_eq,measure_eq _ _ h,Relay.coefficient,Desk.mode]
  split <;> rfl

variable [DecidableEq V] (v : Index V) (t : Finset V)

/-- Arguments for the three passes, entry jumps and three output
references. Traversal and cell writes belong to the passes themselves. -/
def joinSteps : List (Touch V) :=
  [.load,.load,.load,.load,.call,.call,.call,.save,.save,.save]

def choose (z : K → Bool) : Result (Decision V K) :=
  let x := v.fill 0 (readCoefficient d e z)
  let g := pass v (readGroup d e)
  let m := pass v (readMode d e t)
  ⟨⟨g.value,m.value,x.value⟩,
    x.cost + (g.log.length + m.log.length) + (joinSteps (V:=V)).length⟩

theorem choose_eq (h : ∀ x, z x = true ↔ x = 0) :
    choose d e v t z = Relay.choose v t d e := by
  have g : (pass v (readGroup d e)).value =
      fun i => Motion.erase (d.tag e.hub (.inl i)) :=
    funext fun i => (pass_get v _ i).trans (group_eq _ _ _)
  have k : (pass v (readMode d e t)).value =
      fun i => if i ∈ t then Kind.pin else d.mode e.hub (.inl i) :=
    funext fun i => (pass_get v _ i).trans (mode_eq _ _ _ _)
  have m := funext (coefficient_eq d e h)
  simp only [choose,Relay.choose,g,k,m,pass_cost]
  congr 1
  have a : (joinSteps (V:=V)).length = 10 := rfl
  simp only [a,Arms.Dag.steps,List.length_cons,List.length_nil]
  omega

end
end FastLDMI.Gliding.Columns

