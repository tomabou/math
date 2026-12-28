import GMP.Near.Union.Instruction

/-!
# One iteration of the checked depth-first search

A local success terminates the entire traversal immediately.
Only a local miss schedules both child calls and the closing event.
-/

namespace GMP.Near.Union

open GMP.Cluster GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Fixed

abbrev Output (E : Type) := Machine E × Bool
abbrev Saved := Context × Cache × Buffer × Header
abbrev Waiting (E : Type) := Saved × E × ℕ

variable {E : Type}

def popped (z : Request E) (cache : Cache) : Output E :=
  let s := z.1.2
  ((((s.1.1.1,cache),s.1.2),z.2.1.1,0),z.2.2.2.1)

def skip (z : Request E) := ret (popped z z.1.2.1.1.2)

def store (z : Request E) :=
  let change := z.2.2.2.2.1
  let a := Cost.write z.1.2.1.1.2 change.1 change.2
  (popped z a.1,a.2)

def succeeded (z : Waiting E) : Run (Output E) :=
  ret ((((z.2.1,z.1.2.1),z.1.2.2.1),0,z.2.2),true)

def schedule (z : Waiting E) : Run (Output E) :=
  let next := z.1.2.2.2.2.2.2.2
  let b := insert (z.1.2.2.1,next.2)
  (((((z.2.1,z.1.2.1),b.1),next.1,0),false),b.2)

def resume (z : Waiting E) :=
  branch (Cost.eq z.2.2 0) (fun _ => schedule z) (fun _ => succeeded z)

def call (z : Request E) : Call := (z.1.1.2.1,z.2.1.2.2,z.1.1.2.2.2)

def saved (z : Request E) : Saved := (z.1.1,z.1.2.1.1.2,z.1.2.1.2,z.2)

def consult (b : Backend E) (z : Request E) :=
  Cost.bind (b.visit (z.1.2.1.1.1,call z)) fun y => resume (saved z,y)

def dispatch (b : Backend E) (z : Request E) :=
  branch (ret z.2.1.2.1) (fun _ => store z) fun _ =>
  branch (ret z.2.2.1) (fun _ => skip z) fun _ => consult b z

def tick (b : Backend E) (v : Input E) :=
  Cost.bind ((instructionFormula b).run v) fun h => dispatch b (v,h)

theorem checkedSkip :
    Checked Bit (fun z : Request E => keep z.1.1 (skip z)) := by
  have mv : Move Bit (fun z : Request E =>
      (z.1.1,((z.1.2.1,z.2.1.1,(0 : ℕ)),z.2.2.2.1))) := by certify_cost
  exact .value mv

theorem checkedStore :
    Checked Bit (fun z : Request E => keep z.1.1 (store z)) := by
  have a : Move Bit (fun z : Request E =>
      ((z.1.1,z.1.2.1.1.1,z.1.2.1.2,z.2.1.1,z.2.2.2.1),z.1.2.1.1.2)) := by
    certify_cost
  have back : Move Bit (fun v : (Context × E × Buffer × ℕ × Bool) × Cache =>
    (v.1.1,(((v.1.2.1,v.2),v.1.2.2.1),v.1.2.2.2.1,(0 : ℕ)),v.1.2.2.2.2)) := by
    certify_cost
  have put := Checked.update .index a
    (.fst (.fst (.snd (.snd (.snd (.snd .arg)))))) (.snd (.fst (.snd (.snd (.snd (.snd .arg))))))
  exact .output put back

theorem checkedSuccess : Checked Bit (fun z : Waiting E => keep z.1.1 (succeeded z)) := by
  have mv : Move Bit (fun z : Waiting E =>
      (z.1.1,(((z.2.1,z.1.2.1),z.1.2.2.1),(0 : ℕ),z.2.2),true)) := by certify_cost
  exact .value mv

theorem checkedSchedule : Checked Bit (fun z : Waiting E => keep z.1.1 (schedule z)) := by
  have a : Move Bit (fun z : Waiting E =>
    ((z.1.1,z.2.1,z.1.2.1,z.1.2.2.2.2.2.2.2.1),z.1.2.2.1,z.1.2.2.2.2.2.2.2.2)) := by
    certify_cost
  have back : Move Bit (fun v : (Context × E × Cache × ℕ) × Buffer =>
    (v.1.1,(((v.1.2.1,v.1.2.2.1),v.2),v.1.2.2.2,(0 : ℕ)),false)) := by certify_cost
  exact .output (.input a (.frame checkedInsert)) back

theorem checkedResume : Checked Bit (fun z : Waiting E => keep z.1.1 (resume z)) :=
  branchKeep (y := schedule) (z := succeeded)
    (.idx .eq (.snd (.snd .arg)) (.lit .index 0)) checkedSchedule checkedSuccess

theorem checkedConsult (b : Backend E) :
    Checked Bit (fun z : Request E => keep z.1.1 (consult b z)) := by
  have a : Move Bit (fun z : Request E => (saved z,z.1.2.1.1.1,call z)) := by
    simp only [saved,call]
    certify_cost
  exact .pipe (.input a (.frame b.checkedVisit)) checkedResume

theorem checkedDispatch (b : Backend E) :
    Checked Bit (fun z : Request E => keep z.1.1 (dispatch b z)) :=
  branchKeep (.value .bit (.fst (.snd (.fst (.snd .arg))))) checkedStore
    (branchKeep (.value .bit (.fst (.snd (.snd .arg)))) checkedSkip (checkedConsult b))

theorem checkedTick (b : Backend E) :
    Checked Bit (fun v : Input E => keep v.1 (tick b v)) :=
  letKeep (instructionFormula b).check (checkedDispatch b)

end GMP.Near.Union
