import GMP.Time.Sparse

/-!
# Primitive traces

An evaluation returns an output and a finite list. Each member of the
list stands for one scalar operation. The list is mathematical output
of the semantics. Its prefixes are never available to the procedure.
The cost projection is list length, including assignments and control.
-/

namespace GMP.Execution

open GMP.Cost

variable {F X Y Z W : Type} [Field F] [DecidableEq F]

inductive Event where
  | arithmetic
  | compare
  | field
  | zeroTest
  | logic
  | load
  | store
  | assign
  | guard
  deriving DecidableEq, Repr

abbrev Log (X : Type) := X × List Event

def erase (z : Log X) : Run X := (z.1,z.2.length)
def pureVal (x : X) : Log X := (x,[])
def op (e : Event) (x : X) : Log X := (x,[e])

def join (x : Log X) (k : X → Log Y) : Log Y :=
  let y := k x.1
  (y.1,x.2 ++ .assign :: y.2)

def choose (b : Log Bool) (yes no : Unit → Log X) : Log X :=
  let z := if b.1 then yes () else no ()
  (z.1,b.2 ++ .guard :: z.2)

def carry (p : X → Log Y) (z : W × X) : Log (W × Y) :=
  let a := p z.2
  ((z.1,a.1),a.2)

def post (p : Log X) (f : X → Y) : Log Y := (f p.1,p.2)

@[simp] theorem erase_val (z : Log X) : (erase z).1 = z.1 := rfl

theorem erase_join (x : Log X) (k : X → Log Y) :
    erase (join x k) = Cost.bind (erase x) (fun a => erase (k a)) := by
  simp [join,erase,Cost.bind,Nat.add_assoc]

theorem erase_choose (b : Log Bool) (yes no : Unit → Log X) :
    erase (choose b yes no) =
      Cost.branch (erase b) (fun _ => erase (yes ())) (fun _ => erase (no ())) := by
  cases eq : b.1 <;> simp [choose,erase,Cost.branch,eq,Nat.add_assoc]

theorem erase_carry (p : X → Log Y) (z : W × X) :
    erase (carry p z) = Cost.frame (fun a => erase (p a)) z := rfl

theorem erase_post (p : Log X) (f : X → Y) :
    erase (post p f) = (f (erase p).1,(erase p).2) := rfl

/-- Initialization writes one cell at each consecutive index.
The guard after the last write is charged also for an empty array. -/
def fill (x : X) : ℕ → Log (Array X)
  | 0 => (#[],[.guard])
  | i+1 =>
    let z := fill x i
    (z.1.push x,.guard :: .store :: .arithmetic :: z.2)

theorem fill_eq (x : X) (n : ℕ) : erase (fill x n) = Cost.alloc n x := by
  induction n with
  | zero => simp [fill,erase,Cost.alloc]
  | succ i ih =>
    have val := congrArg Prod.fst ih
    have len := congrArg Prod.snd ih
    simp only [erase,Cost.alloc] at val len
    rw [fill]
    simp only [erase,Cost.alloc,val,List.length_cons,len,Array.replicate_succ]
    rfl

/-- Issue a name, increment the free index and set the new length to zero. -/
def fresh (_ : Unit) : Log (Array X) := (#[],[.assign,.arithmetic,.store])

def append (z : Array X × X) : Log (Array X) :=
  (z.1.push z.2,[.load,.store,.arithmetic,.store])

def exchange (z : ℕ × Array X × X) : Log (Array X × X) :=
  if h : z.1 < z.2.1.size then
    ((z.2.1.set z.1 z.2.2 h,z.2.1[z.1]),[.load,.compare,.guard,.load,.store])
  else (z.2,[.load,.compare,.guard])

theorem fresh_eq (u : Unit) : erase (fresh (X:=X) u) = Cost.newArray u := rfl

theorem append_eq (z : Array X × X) : erase (append z) = Cost.appendCell z := rfl

theorem exchange_eq (z : ℕ × Array X × X) :
    erase (exchange z) = Cost.exchangeCell z := by
  unfold exchange Cost.exchangeCell
  split <;> rfl

end GMP.Execution
