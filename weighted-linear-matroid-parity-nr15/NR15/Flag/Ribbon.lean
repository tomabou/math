import NR15.Flag.RotorRun
import NR15.Flag.FringeFlow

/-! A compressed same-pivot run contributes one scalar addition
per old arm. The two new arms of each pale pair have independent
addresses and are loaded separately. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ribbon
open NR53 NR15.Run NR15.Root.Flag Numerical Finset
open NR15.Flag.Ordered Bundle Script
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {n m i j l k h a b w u v r t o : ℕ} {e : Bool} {δ : ℝ}
    {ι : Type*} {T : ι → ℝ}
    {U V : Bundle.Packet}

open NR15.Flag.Rotor
variable {d : Bundle.Fringe.Input}


abbrev Input (F : Type) := (Bundle.Packet × Bool) × ℕ × Mem F × ℤ × ℤ
abbrev Menu := Bundle.Packet × Bool
abbrev View := Menu × Ids

def want (a : Menu) (i : ℕ) := !(a.2) || Bundle.black a.1 i
def ord (a : Menu) := enumerate (want a) (Bundle.count a.1)
def view (a : Menu) : View := (a,ord a)
def address (v : View) (i : ℕ) := name v.1.1 (v.2.2 i)
def ids (v : View) : Ids := (v.2.1,tab 0 v.2.1 (address v))
def flags (v : View) := scatter v.2.1 (address v) (fun _ => true) (fun _ => false)
def keys (v : View) := scatter v.2.1 (address v) v.2.2 (fun _ => 0)
def links (F : Type) [Field F] (v : View) : Mem (Wires.Principal F) :=
  scatter v.2.1 (address v) (fun i => (false,v.2.2 i,0,0)) (fun _ => (false,0,0,0))

def zeroes : Ids := (0,fun _ => 0)
def emptyCode (F : Type) [Field F] : Wires.Code F := (0,fun _ => (0,0,0,0))
def probe (F : Type) [Field F] (j : ℕ) : Query F :=
  (((emptyCode F,zeroes.2),Numerical.Choice.all 0),((fun _ => 0),j),zeroes.2)
def table (P : Bundle.Packet) (a : Mem (Wires.Principal F)) : Wires.Flagged F :=
  ((((emptyCode F,zeroes.2),emptyCode F),(P.1.1,P.2.1,P.2.2.1),zeroes,0),
    ((emptyCode F,emptyCode F),a,zeroes,zeroes),fun _ => zeroes)
def board (v : View) : Roster.Board F :=
  (((v.1.1.1,table v.1.1 (links F v),fun _ _ => 0,zeroes.2,zeroes.2),zeroes),
    zeroes,zeroes.2,fun _ => 0)

def info (a : Input F) : Lane.Meta F :=
  (board (view a.1),a.2.2.1,a.2.2.2.1,0,a.2.2.2.2)

def act (F : Type) [Field F] (a : Menu) : Script.Act F :=
  ((ids (view a),flags (view a)),fun _ => (0,0),probe F 0)
def make (a : Input F) : Rotor.Frame F :=
  (act F a.1,(info a,keys (view a.1),fun _ _ => 0,fun _ => 0),probe F a.2.1)

end NR15.Flag.Ribbon

