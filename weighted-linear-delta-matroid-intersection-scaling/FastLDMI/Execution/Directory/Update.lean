import FastLDMI.Execution.Directory.After
import FastLDMI.Execution.Directory.Merge
import FastLDMI.Execution.Directory.Query

/-! # The three operations on a single mutable directory -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open LDMI Control FastLDMI.Steps
open MM (Result)
noncomputable section

namespace Direct

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}

inductive Command (X : Type) where
  | add (name : X) (visible : Bool)
  | fuse (first second : X)
  | find (name : X)

/-- The observation records the updated handle and any returned key.
An update only returns its new handle. A read leaves it untouched.
No accounting variable occurs in this executable definition. -/
def step (q : Room d) (c : Current X) (s : Workspace X) :
    Command X → Evaluation (Current X × Option X)
  | .add x p =>
    let u := after q c.edits (admit c.data x p) s
    ⟨(u.value,none),u.events⟩
  | .fuse x y =>
    let u := after q c.edits (merge c.data x y) s
    ⟨(u.value,none),u.events⟩
  | .find x =>
    let u := query c.data x
    ⟨(c,u.value),u.events⟩

variable [Fintype X]

def account (u : Registry q) : Command X → Result (Registry q × Option X)
  | .add x p => let v := u.insertOne x p; ⟨(v.value,none),v.cost⟩
  | .fuse x y => let v := u.combine x y; ⟨(v.value,none),v.cost⟩
  | .find x => let v := u.proxy x; ⟨(u,v.value),v.cost⟩

def Tracks (c : Current X) (u : Registry q) : Prop :=
  Good c ∧ c.data = u.table

theorem account_bound (u : Registry q) (k : Command X) :
    (account u k).cost ≤ 512*q.term := by
  cases k with
  | add x p => exact (u.insert_ok x p).2.2
  | fuse a b => exact (u.combine_ok a b).2.2
  | find a =>
    exact (u.proxy_cost a).trans (Nat.mul_le_mul_right _ (by decide))

end Direct
end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

