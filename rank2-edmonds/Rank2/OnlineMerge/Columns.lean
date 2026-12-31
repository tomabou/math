import Rank2.OnlineMerge.Constants
import Rank2.Merge.Columns

/-! At an endpoint each column is addressed directly by a quotient
and remainder, or replaced by the corresponding identity entry. -/
set_option autoImplicit false
namespace Rank2.OnlineMerge
open Online Internal Merge
variable {t c u r : ℕ}

def pickEC (c : ℕ) (i : Key t u r) : EC (pick c i) 256 64 := by
  cases i <;> rw [pick] <;> emit_ec

def loadEC (T : Template c) (i : Key t u r) : EC (Merge.load c i) 256 80 := by
  cases i with
  | item i j =>
    exact ((pickEC c (.item i j)).seq T.read).up (by decide)
  | idle v => rw [Merge.load];emit_ec
  | gate i v =>
    cases v
    · rw [Merge.load];emit_ec
    · exact ((pickEC c (.gate i true)).seq T.read).up (by decide)

def columnsEC (T : Template c) (t u r n : ℕ) : EC (columns t c u r n) 256 8 := by
  emit_ec [loadEC T]

def colRun {a : ℕ} (T : Template c) (t u r n : ℕ) (ha : 256 ≤ a) :
    EC (columns t c u r n) a 8 := (columnsEC T t u r n).mono ha le_rfl

end Rank2.OnlineMerge
