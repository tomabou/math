import GMP.Cords.Ballot
import GMP.Panels.Delta

/-!
# Reading the two column choices at the current day

The first ledger of the edit writer records the largest completed
step of each shell.  A scalar lookup there supplies exactly the
quantity used by the upper entrance test.
-/

namespace GMP.Console

open GMP.Cost GMP.Panels GMP.Near.Fixed GMP.Shell GMP.Queries
open GMP.Panels.Dispatch (Keys)
open GMP.Bands (Slip)
open GMP.Contact (markAt markCode)

abbrev Sheet := Array Meta × Commit.Ledger

def sheet {W : Type} (z : Delta.Room W) : Sheet :=
  (z.1.1.2.1.1,z.1.1.2.1.2.2.1)

theorem sheet_view {W : Type} : View Bit (@sheet W) := by unfold sheet; certify_cost

def count (z : Commit.Ledger × ℕ) := (Commit.terminal z.1 z.2).1

def countCode : Formula Bit count := by
  unfold count Commit.terminal Commit.vacant
  fixed_formula

def slip (z : Sheet × ℕ) : Slip :=
  let t := markAt (z.1.1,false,z.2)
  Bands.slip (t,count (z.1.2,t.1))

def slipCode : Formula Bit slip := by fixed_formula [markCode,countCode,Bands.slipCode]

def pair (z : Sheet × Keys) : Slip × Slip :=
  (slip (z.1,z.2.2.1),slip (z.1,z.2.2.2))

def pairCode : Formula Bit pair := by fixed_formula [slipCode]

def classify (z : Sheet × Keys) := Bands.routing (pair z)

def classifyCode : Formula Bit classify := by fixed_formula [Bands.routingCode,pairCode]

def select (z : Sheet × ℕ × Tracks.Probe) : Bands.OptionAt :=
  Cords.option (z.2.2.2.2.1,Cords.ballot (z.2.1,z.2.2.1),pair (z.1,z.2.2.2.1))

def selectCode : Formula Bit select := by
  fixed_formula [Cords.optionCode,Cords.ballotCode,pairCode]

def ask (z : (Sheet × Cords.Book) × Tracks.Probe) : Tracks.Signal :=
  let a := select (z.1.1,z.1.2.2.1,z.2)
  let x := (z.1.2.1,z.1.2.2.2)
  let u := Cords.ends (x,false,z.2.2.1.2.1)
  let v := Cords.ends (x,false,z.2.2.1.2.2)
  Cords.signal (z.1.2.1,Bands.pass a,Cords.bundle (z.1.2.1,a.1,u,v))

def askCode : Formula Bit ask := by
  fixed_formula [Cords.signalCode,Cords.bundleCode,selectCode,Bands.passCode,Cords.endsCode]

end GMP.Console
