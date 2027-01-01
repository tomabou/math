import FastLDMI.Execution.Subcall.PaidTable
import FastLDMI.Execution.Subcall.Receipt

/-! # Covering all eleven entries in the installed method table -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Subcalls
open Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

namespace Book
variable [Field K] [DecidableEq K] {p : Bank m i K} {b : Book p}
  {op : Task A B} {s : Translation op}

theorem Funded.listed (v : b.Funded) (u : b.Listed s) :
    s.Funded := by
  cases u with
  | harvest => exact Translation.decode_funded (fun _ => ServiceTime.bind_pos _ _)
  | rebuild => exact v.upper.rebuild
  | watch w => exact v.upper.watch w
  | batch w => exact v.upper.batch w
  | prepare w => exact Translation.growth_funded (Pages.fixed_funded p.cfg p.pricer w) _ _
  | sizes => exact v.moves.sizes
  | individual => exact v.moves.individual
  | trial z => exact v.moves.trial z
  | advance => exact v.moves.advance
  | high => exact v.moves.high
  | low z => exact v.moves.low z

theorem Receipt.live {j : CallTree.Job} {l : Tape} (r : b.Receipt j l)
    (v : b.Funded) : Live l := by
  obtain ⟨s,h,e⟩ := r
  exact v.listed h e

end Book

end
end FastLDMI.Subcalls
