import FastLDMI.Execution.Listing.Compile
import FastLDMI.Execution.Subcall.Index

/-! # Eleven service addresses and the argument type selected by each -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Listing
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

/-- The only data carried with an address are a weight array handle
or a zone, when the original procedure takes that parameter. -/
inductive Label (i : ℕ) where
  | harvest
  | rebuild
  | watch (w : Fin i → ℤ)
  | batch (w : Fin i → ℤ)
  | prepare (w : Fin i → ℤ)
  | sizes
  | individual
  | trial (z : Zone)
  | advance
  | high
  | low (z : Zone)

/-- Static code and input and output types of a service. This is
computed from the program and address. -/
structure Slot where
  Source : Type
  Target : Type
  op : Task Source Target
  site : Translation op

def entry {op : Task A B} (s : Translation op) : Slot := ⟨A,B,op,s⟩

def Slot.body (s : Slot) := compile s.site.code
abbrev Slot.Operands (s : Slot) := Script s.body.Arg

variable [Field K] [DecidableEq K] {p : Bank m i K} (b : Book p)

def atLabel : Label i → Slot
  | .harvest => entry (Book.harvest p)
  | .rebuild => entry b.upper.rebuild
  | .watch w => entry (b.upper.watch w)
  | .batch w => entry (b.upper.batch w)
  | .prepare w => entry (Book.prepare p w)
  | .sizes => entry b.moves.sizes
  | .individual => entry b.moves.individual
  | .trial z => entry (b.moves.trial z)
  | .advance => entry b.moves.advance
  | .high => entry b.moves.high
  | .low z => entry (b.moves.low z)

theorem address (z : Label i) : b.Listed (atLabel b z).site := by
  cases z with
  | harvest => exact .harvest
  | rebuild => exact .rebuild
  | watch w => exact .watch w
  | batch w => exact .batch w
  | prepare w => exact .prepare w
  | sizes => exact .sizes
  | individual => exact .individual
  | trial z => exact .trial z
  | advance => exact .advance
  | high => exact .high
  | low z => exact .low z

theorem locate {op : Task A B} {s : Translation op} (h : b.Listed s) :
    ∃ z, atLabel b z = entry s := by
  cases h with
  | harvest => exact ⟨.harvest,rfl⟩
  | rebuild => exact ⟨.rebuild,rfl⟩
  | watch w => exact ⟨.watch w,rfl⟩
  | batch w => exact ⟨.batch w,rfl⟩
  | prepare w => exact ⟨.prepare w,rfl⟩
  | sizes => exact ⟨.sizes,rfl⟩
  | individual => exact ⟨.individual,rfl⟩
  | trial z => exact ⟨.trial z,rfl⟩
  | advance => exact ⟨.advance,rfl⟩
  | high => exact ⟨.high,rfl⟩
  | low z => exact ⟨.low z,rfl⟩

end
end FastLDMI.Listing
