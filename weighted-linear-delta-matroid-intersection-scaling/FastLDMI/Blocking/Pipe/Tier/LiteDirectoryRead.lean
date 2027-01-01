import FastLDMI.Blocking.Pipe.Tier.LiteDirectory

/-! Answer proxy requests by a short scan at the head of each affected bucket. The argument covers arbitrary inputs, including overwritten public names. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

namespace Directory
variable {r : Directory X}

def candidates (r : Directory X) (a : X) :=
  r.points ++ lists r.index (r.points.length+1) (r.key a::r.classes)

def groupOf (r : Directory X) (a : X) :=
  r.listed.filter (fun b => r.key b = r.key a)

theorem Sound.dominates (h : r.Sound) (a : X) :
    Dominates (r.groupOf a) (r.candidates a) := by
  intro b n
  by_cases m : b ∈ r.written
  · refine ⟨b,List.mem_append.mpr (.inl ?_),n,le_rfl⟩
    rwa [h.matchSet,List.mem_toFinset] at m
  obtain ⟨u,w⟩ := mem_filter.mp n
  have p := (h.member b m (r.base b)).mpr ⟨u,rfl⟩
  have x : r.written.card < r.points.length + 1 := by
    rw [h.matchSet]
    exact Nat.lt_succ_of_le (List.toFinset_card_le _)
  obtain ⟨c,t,z,f⟩ := obtain_first (h.descending _) p m x
  obtain ⟨s,j⟩ := (h.member c z _).mp (List.take_subset _ _ t)
  simp only [key,m,if_false] at w
  have y : r.base b ∈ r.key a::r.classes := by
    by_cases e : r.base b ∈ r.classes
    · exact .tail _ e
    exact List.mem_cons.mpr (.inl ((h.clear _ e).symm.trans w))
  refine ⟨c,List.mem_append.mpr (.inr (lists_mem y t)),mem_filter.mpr ⟨s,?_⟩,f⟩
  simpa only [key,z,if_false,j] using w

theorem size (r : Directory X) (a : X) :
    (r.candidates a).length ≤ r.age + (r.age+1)*(r.age+1) := by
  have p := lists_size r.index (r.points.length+1) (r.key a::r.classes)
  rw [List.length_cons] at p
  rw [candidates,List.length_append]
  apply Nat.add_le_add
  · unfold age;omega
  exact p.trans (Nat.mul_le_mul (by unfold age;omega) (by unfold age;omega))

/-- Each list cell read is bounded independently of the number of
repetitions in the candidate list. The filter uses two direct key
lookups and one membership test, followed by the maximum update. -/
def query (r : Directory X) (a : X) : Result (Option X) :=
  let ls := r.candidates a
  let readKey := callWith 2 + 3*fetch1+test1+produce 1
  let bucketCost := test1+fetch1+2*pass1+2*arith1+callWith 2
  let elementCost := readNode 2+test1+produce 2+2*pass1+
    test1+readNode 2+fetch1+2*readKey+test1+test1+test1+produce 1
  ⟨selectTop (r.groupOf a) ls,
    fields 8+readKey+produce 2+2*callWith 3+produce 1+
    (r.classes.length+1)*bucketCost+ls.length*elementCost⟩

theorem Sound.query (h : r.Sound) (d : Arms.Dag.Order X) (a : X) :
    (r.query a).value = d.peak (r.groupOf a) := selectTop_eq d _ (h.dominates a)

theorem Sound.proxy (h : r.Sound) (d : Arms.Dag.Order X) (b : Memo X I K)
    (e : r.key = b.key) (a : X) :
    (r.query a).value = find d r.listed b a := by rw [h.query d,groupOf,e];rfl

end Directory

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

