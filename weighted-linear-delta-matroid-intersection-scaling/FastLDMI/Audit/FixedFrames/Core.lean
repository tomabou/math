import FastLDMI.Blocking.FixedTask

/-! A closed call alphabet for the fixed-table solver.  A call contains
its actual inputs.  Its result and charge are both projections of the
same installed child.  Local instructions carry one step each. -/

set_option linter.unusedSectionVars false
set_option maxRecDepth 3500
set_option maxHeartbeats 500000

namespace FastLDMI.FixedFrames
open LDMI Blocking MM
noncomputable section

variable {T I K : Type} [DecidableEq T] [DecidableEq I]
    [Fintype T] [Fintype I] [Field K] [DecidableEq K]

structure Device (T I : Type) where
  g : Kernels
  tt : Axis T
  ii : Axis I

abbrev Table (T I K : Type) := LDMI.Mat (Axes T I) K
abbrev Shell (T I K : Type) [Fintype I] := HI.Frozen T I (HI.Code.Bank I) K
abbrev Response (T I K : Type) [Fintype I] := HI.Code.Output T I (HI.Code.Bank I) K

inductive Job (T I K : Type) [Fintype I] : Type → Type 1 where
  | trim (m : Table T I K) (live : Finset T) : Job T I K (Table T I K)
  | shortest (m : Table T I K) : Job T I K (Response T I K)
  | block (cap d : ℕ) (F : Shell T I K) : Job T I K (Regions.Solution T I)
  | request (t : Finset T) (s : Finset I) : Job T I K (Finset (Axes T I))
  | pivot (m : Table T I K) (s : Finset (Axes T I)) : Job T I K (Bool × Table T I K)
  | erase (live t : Finset T) : Job T I K (Finset T)
  | clearT : Job T I K (Finset T)
  | clearI : Job T I K (Finset I)
  | combine (t u : Finset T) (s q : Finset I) : Job T I K (Finset T × Finset I)

def fire {R : Type} [DecidableEq R] [Fintype R] {z : HI.Schedule T I R}
    {A B : Type} {f : A → B} {t : A → ℕ}
    (_ : HI.Code.Run z K f t) (x : A) : Result B := ⟨f x,t x⟩

def dispatch (c : Device T I) : {A : Type} → Job T I K A → Result A
  | _, .trim m live => Fixed.materialize c.tt c.ii m live
  | _, .shortest m => fire (HI.Code.program (HI.Code.standard c.tt c.ii) K) m
  | _, .block cap d F =>
      let z := HI.Code.standard c.tt c.ii
      Regions.block z.axis c.tt c.ii z.reserve 0 c.g.thin cap d F
  | _, .request t s => Fixed.request c.tt c.ii t s
  | _, .pivot m s => AxisPivot.run c.g (c.tt.sum (c.ii.sum c.ii)) m s
  | _, .erase live t => Fixed.remove c.tt live t
  | _, .clearT => Cells.mask c.tt fun _ => Cells.off
  | _, .clearI => Cells.mask c.ii fun _ => Cells.off
  | _, .combine t u s q => Fixed.combine c.tt c.ii t u s q

/-- Fixed scalar or handle slots. Reading or writing a handle moves
one reference. Allocating the referenced array is a separate child. -/
inductive Slot where
  | terminals | pairs | matrix | live | bank | trimmed | victory
  | gain | distance | found | counter | budget
  | outTerm | outPair | outMatrix | outLive

inductive Target where
  | trim | shortest | block | request | pivot | erase
  | clearT | clearI | combine | advance | recur | append

inductive Op where
  | load (s : Slot)
  | store (s : Slot)
  | literal (v : ℕ)
  | write (s : Slot) (v : ℕ)
  | null
  | invoke (t : Target)
  | plus (a b : ℕ)
  | minus (a b : ℕ)
  | times (a b : ℕ)
  | le (a b : ℕ)
  | branch (b : Bool)
  | testZero (n : ℕ)
  | testTag (b : Bool)

inductive Event (T I K : Type) [Fintype I] : Type 1 where
  | one (op : Op)
  | call {A : Type} (job : Job T I K A)

def charge (c : Device T I) : Event T I K → ℕ
  | .one _ => 1
  | .call j => (dispatch c j).cost

def bill (c : Device T I) (l : List (Event T I K)) : ℕ :=
  (l.map (charge c)).sum

def steps (l : List Op) : List (Event T I K) := l.map .one

theorem bill_append (c : Device T I) (l r : List (Event T I K)) :
    bill c (l ++ r) = bill c l + bill c r := by
  simp only [bill, List.map_append, List.sum_append]

theorem bill_steps (c : Device T I) (l : List Op) :
    bill (K:=K) c (steps l) = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [bill, steps, List.map_cons, List.sum_cons, charge, List.length_cons] at *
    omega

structure Trace (T I K A : Type) [Fintype I] : Type 1 where
  value : A
  events : List (Event T I K)

variable {A : Type}

def issue (c : Device T I) (j : Job T I K A) : Trace T I K A :=
  ⟨(dispatch c j).value,[.call j]⟩

def Trace.result (x : Trace T I K A) (c : Device T I) : Result A :=
  ⟨x.value,bill c x.events⟩

theorem issue_val (c : Device T I) (j : Job T I K A) :
    (issue c j).value = (dispatch c j).value := rfl

theorem bill_issue (c : Device T I) (j : Job T I K A) :
    bill c (issue c j).events = (dispatch c j).cost := by
  simp only [bill, issue, List.map_cons, List.map_nil, List.sum_cons, charge,
    List.sum_nil, Nat.add_zero]

theorem val_eq {x : Trace T I K A} {c : Device T I} {r : Result A}
    (h : x.result c = r) : x.value = r.value := congrArg Result.value h

theorem bill_eq {x : Trace T I K A} {c : Device T I} {r : Result A}
    (h : x.result c = r) : bill c x.events = r.cost := congrArg Result.cost h

end
end FastLDMI.FixedFrames
