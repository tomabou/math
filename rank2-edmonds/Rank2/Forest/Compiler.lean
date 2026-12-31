import Rank2.Forest.Machine4

/-! The generated length is additive over all local terms and all
edges of factored path tests. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit

variable {α K : Type} [Field K] (x : α → K)

def Term.compile (a : Term α) : List (Step α) :=
  [.start] ++ a.factors.map Step.times ++ [.collect a.neg]

def Sum.compile (a : Sum α) : List (Step α) :=
  a.terms.flatMap Term.compile ++ [.finish]

def track (a : List (Sum α)) := a.flatMap Sum.compile
def score (x : α → K) (a : List (Sum α)) := (a.map (Sum.value x)).prod
def size (a : List (Sum α)) := (a.map fun t => t.weight+1).sum

def Test.compile (a : Test α) : List (Step α) :=
  [.duplicate] ++ track a.first ++ [.exchange] ++ track a.second ++ [.result a.negate]

def Test.value (x : α → K) (a : Test α) :=
  score x a.first + sign a.negate * score x a.second

def Test.weight (a : Test α) := 3 + size a.first + size a.second

def compile (l : List (Test α)) := l.flatMap Test.compile
def total (x : α → K) (l : List (Test α)) := (l.map (Test.value x)).prod
def weight (l : List (Test α)) := (l.map Test.weight).sum

theorem times_ok (l : List α) (r : Registers K) :
    run x r (l.map Step.times) = {r with term := r.term * (l.map x).prod} := by
  induction l generalizing r with
  | nil => simp [run]
  | cons a l ih => simp only [List.map_cons,run,ih,Step.run,List.prod_cons,mul_assoc]

theorem Term.compile_ok (a : Term α) (r : Registers K) :
    run x r a.compile = ⟨r.acc,r.saved,r.poly+r.acc*a.value x,0⟩ := by
  simp only [compile,run_append,run,Step.run,times_ok,value]
  congr 1
  ring

theorem poly_ok (l : List (Term α)) (r : Registers K) :
    (run x r (l.flatMap Term.compile)).acc = r.acc ∧
    (run x r (l.flatMap Term.compile)).saved = r.saved ∧
    (run x r (l.flatMap Term.compile)).poly = r.poly+r.acc*(l.map (Term.value x)).sum := by
  induction l generalizing r with
  | nil => simp [run]
  | cons t l ih =>
    rw [List.flatMap_cons,run_append,Term.compile_ok]
    obtain ⟨ha,hb,hc⟩ := ih ⟨r.acc,r.saved,r.poly+r.acc*t.value x,0⟩
    exact ⟨ha,hb,hc.trans (by simp [mul_add,add_assoc])⟩

theorem Sum.compile_ok (a : Sum α) (u v : K) :
    run x ⟨u,v,0,0⟩ a.compile = ⟨u*a.value x,v,0,0⟩ := by
  obtain ⟨_,hb,hc⟩ := poly_ok x a.terms ⟨u,v,0,0⟩
  simp only [compile,run_append,run,Step.run,value,hb,hc,zero_add]

theorem track_ok (a : List (Sum α)) (u v : K) :
    run x ⟨u,v,0,0⟩ (track a) = ⟨u*score x a,v,0,0⟩ := by
  unfold track score
  induction a generalizing u with
  | nil => simp [run]
  | cons t l ih =>
    rw [List.flatMap_cons,run_append,Sum.compile_ok,ih,List.map_cons,List.prod_cons,mul_assoc]

theorem Test.compile_ok (a : Test α) (u : K) :
    run x ⟨u,0,0,0⟩ a.compile = ⟨u*a.value x,0,0,0⟩ := by
  simp only [compile,run_append,run,Step.run,track_ok,value]
  congr 1
  ring

theorem compile_ok (l : List (Test α)) (u : K) :
    run x ⟨u,0,0,0⟩ (compile l) = ⟨u*total x l,0,0,0⟩ := by
  unfold compile total
  induction l generalizing u with
  | nil => simp [run]
  | cons t l ih =>
    rw [List.flatMap_cons,run_append,Test.compile_ok,ih,List.map_cons,List.prod_cons,mul_assoc]

theorem product_at_zero (l : List (Test α)) :
    ((compile l).map (Step.value x)).prod 0 0 = total x l := by
  have he := run_eq x ⟨1,0,0,0⟩ (compile l)
  rw [compile_ok,one_mul] at he
  simpa [Registers.row,Matrix.mul_apply,Fin.sum_univ_succ] using
    congrArg (fun M => M () 0) he

@[simp] theorem Term.length (a : Term α) : a.compile.length = a.weight := by
  simp [compile,weight]

@[simp] theorem Sum.length (a : Sum α) : a.compile.length = a.weight+1 := by
  simp [compile,weight,List.length_flatMap]

@[simp] theorem track_length (a : List (Sum α)) : (track a).length = size a := by
  simp [track,size,List.length_flatMap]

@[simp] theorem Test.length (a : Test α) : a.compile.length = a.weight := by
  simp [compile,weight]
  omega

@[simp] theorem length (l : List (Test α)) : (compile l).length = weight l := by
  simp [compile,weight,List.length_flatMap]

end Rank2.Forest.Circuit
