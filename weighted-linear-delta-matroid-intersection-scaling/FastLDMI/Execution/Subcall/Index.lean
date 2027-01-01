import FastLDMI.Execution.Subcall.Book

/-! # Only translations in the installed table may be used -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Subcalls
open Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

namespace Book
variable [Field K] [DecidableEq K] {p : Bank m i K}
  {op : Task A B} (b : Book p)

inductive Listed : {A B : Type} → {t : Task A B} → Translation t → Prop
  | harvest : Listed (Book.harvest p)
  | rebuild : Listed b.upper.rebuild
  | watch (w : Fin i → ℤ) : Listed (b.upper.watch w)
  | batch (w : Fin i → ℤ) : Listed (b.upper.batch w)
  | prepare (w : Fin i → ℤ) : Listed (Book.prepare p w)
  | sizes : Listed b.moves.sizes
  | individual : Listed b.moves.individual
  | trial (z : Zone) : Listed (b.moves.trial z)
  | advance : Listed b.moves.advance
  | high : Listed b.moves.high
  | low (z : Zone) : Listed (b.moves.low z)

theorem get (u : CallTree.Service p op) :
    ∃ s : Translation op, b.Listed s := by
  cases u with
  | harvest => exact ⟨_,.harvest⟩
  | rebuild => exact ⟨_,.rebuild⟩
  | watch w => exact ⟨_,.watch w⟩
  | batch w => exact ⟨_,.batch w⟩
  | prepare w => exact ⟨_,.prepare w⟩
  | sizes => exact ⟨_,.sizes⟩
  | individual => exact ⟨_,.individual⟩
  | trial z => exact ⟨_,.trial z⟩
  | advance => exact ⟨_,.advance⟩
  | high => exact ⟨_,.high⟩
  | low z => exact ⟨_,.low z⟩

theorem service {s : Translation op} (h : b.Listed s) :
    CallTree.Service p op := by
  cases h with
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

theorem exact_menu : CallTree.Service p op ↔ ∃ s : Translation op, b.Listed s :=
  ⟨b.get,fun ⟨_,w⟩ => b.service w⟩

end Book

end
end FastLDMI.Subcalls
