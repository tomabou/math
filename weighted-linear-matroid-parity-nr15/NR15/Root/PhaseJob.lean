import NR15.Root.PhaseCook

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Phase
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

open Vault Port
variable {F : Type} [Field F] [DecidableEq F] {G R h q n m o k j : ℕ}
    {ε : ℝ} {v : View F} {y y' : Answer} {D D' : Factors F}

abbrev Input (F : Type) := (ℕ × ℕ) × (View F × Answer) × Pair F
abbrev Parts (F : Type) := Input F × Output F
abbrev Check (F : Type) := (Input F × Output F) × Factors F
abbrev Result (F : Type) := (Stack × Product F) × Bool × Pair F

def actual (x : Input F) : Batch F := (x.2.1,x.2.2.1)
def since (x : Input F) : Batch F := (x.2.1,x.2.2.2)

def selected (x : Input F) : Factors F :=
  if compress x.1.1 x.1.2 then (pressed (since x)).2.2 else (pressed (actual x)).2.2

def control (x : Check F) : ℕ × ℕ × ℕ :=
  (x.1.1.1.1,x.1.1.1.2,Port.width x.2)

def request (x : Check F) : FlushArg F :=
  (x.1.1.2.1,(x.1.1.1.1,early x.1.1.1.1 x.1.1.1.2),x.2)

def inputCheck (x : Input F) : Check F := ((x,pressed (actual x)),selected x)

def redo (x : Check F) := let u := control x; replace u.1 u.2.1 u.2.2
def resetHere (x : Check F) := let u := control x; changeBase u.1 u.2.1 u.2.2

def printed (x : Check F) (D : Factors F) : Result F :=
  let cur : Plate F := (x.1.1.2.1.2,D)
  let base := if resetHere x then cur else x.1.1.2.2.2
  ((x.1.2.1,x.1.2.2.1),redo x,cur,base)

def chosenTable (x : Check F) :=
  if redo x then clearGrid x.1.1.2.1.1 x.2 x.1.1.2.1.2 else x.2

def outcome (x : Input F) := printed (inputCheck x) (chosenTable (inputCheck x))

theorem fixed_redo : Fixed F (redo (F:=F)) :=
  (show Fixed F (control (F:=F)) by circuit).seq fixed_replace

theorem fixed_reset : Fixed F (resetHere (F:=F)) :=
  (show Fixed F (control (F:=F)) by circuit).seq fixed_change

theorem fixed_request : Fixed F (request (F:=F)) := by
  have x := Fixed.var (F:=F) (X:=Check F)
  exact x.fst.fst.snd.fst.pair ((x.fst.fst.fst.fst.pair
    (x.fst.fst.fst.seq fixed_early)).pair x.snd)

theorem fixed_printed : Fixed F (fun x : Check F × Factors F => printed x.1 x.2) := by
  have x := Fixed.var (F:=F) (X:=Check F × Factors F)
  have cur := x.fst.fst.fst.snd.fst.snd.pair x.snd
  have y := x.fst.fst.snd
  exact (y.fst.pair y.snd.fst).pair ((x.fst.seq fixed_redo).pair (cur.pair
    ((x.fst.seq fixed_reset).branch cur x.fst.fst.fst.snd.snd.snd)))

def stage (F : Type) [Field F] [DecidableEq F] (u : 0 < ε) :
    Job F (Parts F) (Factors F) :=
  Job.toggle (fun x => compress x.1.1.1 x.1.1.2)
    ((show Fixed F (fun x : Parts F => x.1.1) by circuit).seq fixed_compress)
    ((Job.step (fun x => since x.1) (by circuit)).seq <|
      (press F u).seq (Job.step (fun x => x.2.2) (by circuit)))
    (Job.step (fun x => x.2.2.2) (by circuit))

def selectJob (F : Type) [Field F] [DecidableEq F] (u : 0 < ε) :
    Job F (Check F) (Factors F) :=
  Job.toggle redo fixed_redo
    ((Job.step request fixed_request).seq (clearJob F u))
    (Job.step Prod.snd (by circuit))

def revise (F : Type) [Field F] [DecidableEq F] (u : 0 < ε) :
    Job F (Input F) (Result F) :=
  ((press F u).along actual (by circuit)).seq <|
    ((stage F u).along _root_.id (by circuit)).seq <|
      ((selectJob F u).along _root_.id (by circuit)).seq
        (Job.step _ fixed_printed)

end NR15.Root.Board.Phase
