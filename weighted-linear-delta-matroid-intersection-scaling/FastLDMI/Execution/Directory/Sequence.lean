import FastLDMI.Execution.Directory.Balance

/-! # Observing successive uses of the same handle, including the returned keys -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open LDMI Control FastLDMI.Steps
open MM (Result)
noncomputable section

namespace Direct

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}

/-- These lists are observations of the caller's requests. The caller's
control operations are charged in the caller. The observations below
only concatenate events of directory operations. -/
abbrev Requests (X : Type) := List (Command X × Workspace X)

def history (q : Room d) (c : Current X) :
    Requests X → Evaluation (Current X × List (Option X))
  | [] => ⟨(c,[]),[]⟩
  | (k,s)::l =>
    let a := step q c s k
    let r := history q a.value.1 l
    ⟨(r.value.1,a.value.2::r.value.2),a.events ++ r.events⟩

variable [Fintype X]

def bills (u : Registry q) :
    Requests X → Registry q × List (Option X) × List ℕ
  | [] => (u,[],[])
  | (k,_)::l =>
    let v := account u k
    let w := bills v.value.1 l
    (w.1,v.value.2::w.2.1,v.cost::w.2.2)

/-- The computed charge is the least admissible deposit, including
when an update consumes the entire stored balance. -/
theorem minimal {c : Current X} {u : Registry q} (h : Tracks c u)
    (s : Workspace X) (k : Command X) (n : ℕ) :
    (account u k).cost ≤ n ↔
      (step q c s k).events.length + (account u k).value.1.credit ≤ n + u.credit := by
  rw [(step_balance h s k).2.2,Nat.sub_le_iff_le_add]

end Direct
end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

