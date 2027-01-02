import NR15.Flag.HearthWhite
import NR15.Flag.RampTally
import NR15.Flag.FoamPay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Cassette
open NR53 NR53.Front NR53.Phys NR53.Phys.Bands Finset Module
open NR15.Run NR15.Tier NR15.Flag.Numerical NR15.Flag.Ordered NR15.Root
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {X Y : Type}

/-- Numerical zeroes and empty memories for initializing the log and
its history. -/
class RoomZero (F X : Type) [Field F] [DecidableEq F] where
  val : X
  fixed : ∀ Y : Type, Fixed F (fun _ : Y => val)

namespace RoomZero
scoped instance scalar : RoomZero F F := ⟨0,fun _ => Fixed.lit 0⟩
scoped instance amount : RoomZero F ℕ := ⟨0,fun _ => Fixed.num 0⟩
scoped instance price : RoomZero F ℤ := ⟨0,fun _ => Fixed.int 0⟩
scoped instance bit : RoomZero F Bool := ⟨false,fun _ => Fixed.bit false⟩
scoped instance pair [a : RoomZero F X] [b : RoomZero F Y] : RoomZero F (X × Y) :=
  ⟨(a.val,b.val),fun _ => (a.fixed _).pair (b.fixed _)⟩
scoped instance mem [a : RoomZero F X] : RoomZero F (Mem X) :=
  ⟨fun _ => a.val,fun _ => (a.fixed _).empty⟩
end RoomZero
open scoped RoomZero

def blank (F : Type) [Field F] [DecidableEq F] (X : Type) [a : RoomZero F X] := a.val
theorem zero [a : RoomZero F X] : Fixed F (fun _ : Y => blank F X) := a.fixed _

open Station.Menu
abbrev History (F : Type) :=
  Mem (Hearth.Demand F × Copper.Reply F) × Mem (Hearth.Bid F)
abbrev Record (F : Type) := Ramp.Bridge.Book F × History F

set_option synthInstance.maxSize 20000
def initial (F : Type) [Field F] [DecidableEq F] := blank F (Record F)
theorem fixed : Fixed F (fun _ : X => initial F) := zero (X:=Record F) (F:=F)

end NR15.Flag.Aux.Cassette
