import GMP.Execution.Physical

/-!
# A client of the physical execution rules

Reserve a table, write one entry and look up a possibly different key.
The expected event list below is written out independently of the code.
-/

namespace GMP.Execution.RunTable

open GMP.Cost (Sparse)

variable (F : Type) [Field F] [DecidableEq F]

def put (i v : ℕ) : Code F Sparse Sparse :=
  .input (.save (.pair .index .index) (.lit (.pair .index .index) (i,v))) .sparseWrite

def get (i : ℕ) : Code F Sparse ℕ :=
  .observe (.input (.pair .arg (.lit .index i)) .sparse)

def client (i v j : ℕ) : Code F ℕ ℕ :=
  .pipe .reserve (.pipe (put F i v) (get F j))

private def header : List Event :=
  [.arithmetic,.assign,.assign,.arithmetic,.assign,.assign]

private def locate : List Event :=
  [.arithmetic,.assign,.load,.assign,.compare,.assign,.arithmetic,.assign,
   .arithmetic,.assign,.load,.assign,.compare,.assign,.logic,.assign]

private def lookup : List Event :=
  locate ++ [.assign,.arithmetic,.assign,.arithmetic,.assign,.load,.assign,.guard]

private def update : List Event :=
  [.compare,.guard] ++ locate ++ [.assign,.guard,.assign,
   .arithmetic,.assign,.arithmetic,.assign,.arithmetic,.assign,
   .arithmetic,.assign,.arithmetic,.assign,.store,.assign,.store,.assign,.store]

def expected (ok : Bool) : List Event :=
  header ++ [.assign] ++ (if ok then update else [.compare,.guard]) ++ [.assign] ++ lookup

example : (expected true).length = 68 := rfl
example : (expected false).length = 34 := rfl

/-- Build the execution directly from the three concrete kernels.
The write and the read must work for every backing of their input. -/
theorem derive (n i v j : ℕ) :
    (client F i v j).Executes n
      ((if i = j ∧ i < n then v else 0),expected (decide (i < n))) := by
  let a := Table.make n
  let b := Table.write (a.1,i,v)
  let c := Table.read (b.1,j)
  change Physical.join (Physical.reserve F n)
    (fun s => Physical.join (Physical.write F (s,i,v)) (fun t => Physical.read F (t,j))) _
  refine ⟨a,?_,(c.1,b.2 ++ .assign :: c.2),?_,?_⟩
  · refine ⟨(Direct.routines F).1,?_⟩
    intro base cells h
    obtain ⟨events,frontier,start,valid,_⟩ := Table.reservation F base n cells h
    exact ⟨frontier,start,valid,events⟩
  · refine ⟨b,?_,c,?_,rfl⟩
    · exact ⟨(Direct.routines F).2.2,fun _ h => Table.writeCells_realizes F h i v⟩
    exact ⟨(Direct.routines F).2.1,fun _ h => Table.readCells_eval F h j⟩
  have size : a.1.size = n := rfl
  by_cases ok : i < n
  · simp only [c,b,Table.read,Table.write,choose,op,size,ok,decide_true,ite_true,
      Cost.Sparse.changed_value]
    rfl
  simp only [c,b,Table.read,Table.write,choose,op,size,ok,decide_false,Bool.false_eq_true,
    ite_false,pureVal,and_false]
  rfl

theorem hit (v : ℕ) : (client F 1 v 1).Executes 2 (v,expected true) :=
  derive F 2 1 v 1

example (v : ℕ) : (client F 1 v 0).Executes 2 (0,expected true) := derive F 2 1 v 0
example (v : ℕ) : (client F 1 v 2).Executes 2 (0,expected true) := derive F 2 1 v 2
example (v : ℕ) : (client F 2 v 2).Executes 2 (0,expected false) := derive F 2 2 v 2
example (v : ℕ) : (client F 0 v 0).Executes 0 (0,expected false) := derive F 0 0 v 0

theorem wrong_answer (v : ℕ) : ¬ (client F 1 v 1).Executes 2 (v+1,expected true) := by
  intro h
  exact Nat.succ_ne_self v (congrArg Prod.fst (((client F 1 v 1).terminates 2).unique h (hit F v)))

theorem no_shortcut (v : ℕ) {es : List Event} (short : es.length < 68) :
    ¬ (client F 1 v 1).Executes 2 (v,es) := by
  intro h
  have e := ((client F 1 v 1).terminates 2).unique h (hit F v)
  exact (Nat.ne_of_lt short) (congrArg (fun z : Log ℕ => z.2.length) e)

/-- The data cell may hold a nonzero word. The old position and the old
reverse key agree, yet no key belongs to the empty dense prefix. -/
theorem stale_data (v : ℕ) : ¬ Physical.read F ((Table.make 1).1,0) (v+1,lookup) := by
  intro h
  have bad := h.2 (1,0,#[0,v+1,0]) (Table.realizes_make 1 #[0,v+1,0] rfl)
  exact Nat.succ_ne_zero v (congrArg Prod.fst bad).symm

/-- Swap the first two operations while preserving the event count. -/
private def swapped : List Event := .assign :: .arithmetic :: (expected true).drop 2

example : swapped.length = 68 := rfl

theorem wrong_order (v : ℕ) : ¬ (client F 1 v 1).Executes 2 (v,swapped) := by
  intro h
  have e := ((client F 1 v 1).terminates 2).unique h (hit F v)
  have bad : Event.assign = Event.arithmetic := congrArg (fun z : Log ℕ => z.2.headD .guard) e
  cases bad

/-- The first loop inserts a key. The next overwrites it and stops
on the very first iteration, with no second index increment. -/
def twice : Code F ℕ ℕ :=
  .pipe .reserve <|
  .pipe (.loop (.lit .index 1) (.input .snd (put F 1 7))) <|
  .pipe (.untilFlag (.lit .index 4)
    (.input .snd (.output (put F 1 31) (.save .bit (.lit .bit true))))) (get F 1)

private def overwrite : List Event :=
  header ++ [.assign,.guard] ++ update ++ [.arithmetic,.guard,.assign,.guard] ++
  update ++ [.guard,.assign] ++ lookup

example : overwrite.length = 110 := rfl

theorem early : (twice F).Executes 2 (31,overwrite) :=
  ((twice F).executes_iff 2 _).mpr rfl

#print axioms derive
#print axioms wrong_order
#print axioms early

end GMP.Execution.RunTable
