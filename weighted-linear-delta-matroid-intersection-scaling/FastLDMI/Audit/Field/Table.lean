import FastLDMI.Audit.Field.Rows

/-! Connect scalar writes to both observations of the actual
`LDMI.Code.tab` in the trace-free evaluator. -/
namespace FastLDMI.Audit.FieldCheck.Address
open LDMI

variable {K W I A B : Type} {d : Axis I} {o : Ops K W} {q : A × I → B}

def write (k : LoopBound d) (p : Code o q) (x : A) (m : Buffer B) :
    MM.Result (Buffer B) :=
  let r := fill (fun i => p.run (x,i)) k.indices 0 m
  ⟨r.value,k.evaluate.trace.length+1+r.cost⟩

theorem table (k : LoopBound d) (p : Code o q) (x : A) (m : Buffer B) :
    let a := (Code.tab d k p).run x
    let t := write k p x m
    represents d a.value t.value ∧ t.cost = a.time := by
  obtain ⟨r,u,_⟩ := (Code.tab d k p).total x
  rw [Code.run_eq u]
  rw [Code.Exec] at u
  obtain ⟨w,t,h,rfl⟩ := u
  refine ⟨fun i => contents (enumerate k) h m i (k.full.symm ▸ d.contains i),?_⟩
  simp only [write,ticks h,Execution.count,Execution.tab,List.length_append,List.length_cons]
  omega

theorem stale (k : LoopBound d) (p : Code o q) (x : A) (m m' : Buffer B) :
    let a := write k p x m
    let b := write k p x m'
    a.cost = b.cost ∧ ∀ j < k.evaluate.value, a.value j = b.value j := by
  obtain ⟨r,u⟩ := table k p x m
  obtain ⟨s,v⟩ := table k p x m'
  refine ⟨u.trans v.symm,fun j h => ?_⟩
  obtain ⟨i,e,_⟩ := Cursor.legal d ((steps k).1 ▸ h)
  rw [← number] at e
  exact e ▸ (r i).trans (s i).symm

end FastLDMI.Audit.FieldCheck.Address
