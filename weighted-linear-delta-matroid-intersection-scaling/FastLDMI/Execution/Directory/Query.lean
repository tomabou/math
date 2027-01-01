import FastLDMI.Execution.Directory.Bucket

/-! # Proxy query with no list concatenation, filtering, copying or length query -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open LDMI Control FastLDMI.Steps
open MM (Result)
noncomputable section

namespace Direct

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}

/-- The two phases use one handle to the directory. The running count
starts at one and includes each point visited. The accumulator of the
first phase supplies the initial value of the second. -/
def query (r : Directory X) (a : X) : Evaluation (Option X) :=
  let k := lookup r a
  let names := k.value :: r.classes
  let z := points r a r.points 1 none
  let u := buckets r a z.value.1 names z.value.2
  ⟨u.value,
    [.load,.load,.load,.load,.load,.load,.load,.load] ++ k.events ++
    [.load,.load,.store,.store,.jump] ++
    [.literal,.literal,.load,.store,.store,.jump] ++ z.events ++
    [.load,.load,.load,.store,.store,.jump] ++ u.events ++ [.load,.store,.jump]⟩

theorem duration (p c l : ℕ) :
    8 + keyCharge + 5 + 6 + (1+p*itemCharge) + 6 +
        (1+(c+1)*bucketCharge+l*itemCharge) + 3 =
    fields 8+keyCharge+produce 2+2*callWith 3+produce 1+
      (c+1)*bucketCharge+(p+l)*itemCharge := by
  rw [Nat.add_mul p l itemCharge]
  have u : fields 8+keyCharge+produce 2+2*callWith 3+produce 1 = 8+keyCharge+22 := rfl
  omega

theorem query_exact (r : Directory X) (a : X) :
    (query r a).Emits (r.query a).value (r.query a).cost := by
  obtain ⟨w,v⟩ := points_ok r a r.points 1 none
  obtain ⟨k,t⟩ := lookup_ok r a
  rw [Nat.add_comm 1 r.points.length] at w
  obtain ⟨f,g⟩ := buckets_ok r a (r.points.length+1) (r.key a::r.classes)
    (fold (r.groupOf a) none r.points)
  simp only [query,Evaluation.Emits,w,v,k,t,f,g,List.length_append,List.length_cons,List.length_nil]
  refine ⟨?_,?_⟩
  · rw [← fold_join,fold_eq]
    rfl
  · unfold Directory.query Directory.candidates
    simp only [List.length_append]
    exact duration r.points.length r.classes.length
      (lists r.index (r.points.length+1) (r.key a::r.classes)).length

end Direct
end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

