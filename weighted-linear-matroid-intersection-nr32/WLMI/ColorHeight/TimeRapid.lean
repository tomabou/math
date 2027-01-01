import WLMI.ColorHeight.TimeHalf
import WLMI.ColorHeight.TimeSparse
import WLMI.Delay.RapidParameter
import WLMI.Delay.RapidScale

/-! # Unconditional timing for the concrete shared-tape refiner -/
noncomputable section
namespace WLMI.ThreadBits.Digits.RapidTime
open Model Layer Rapid
variable {K : Type} [Field K] [DecidableEq K] {n r h l k N : ℕ}
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

def opening (n r h l k N : ℕ) :=
  Rapid.setupFee n r + (2+(2+HalfTime.search r n (Half.width r) h l k N)+1+
    Rapid.resetFee n r h l)

def closing (M : MM.Shapes) (n r h l : ℕ) :=
  Rapid.branchFee n l + SparseTime.phase M h l r n + (2+2) + 1

def step (M : MM.Shapes) (n r h l k N : ℕ) :=
  Rapid.testFee r n + 1 +
    ((2+2)+(2+opening n r h l k N+1+closing M n r h l+2))

def loop (M : MM.Shapes) (n r h l k N : ℕ) :=
  2+1+(1+(r+1)*(7+step M n r h l k N+3))

def full (M : MM.Shapes) (n r h l k N : ℕ) :=
  (2+(2+Rapid.loadFee n r)+1+loop M n r h l k N)+2+
    (2+(2+Rapid.unloadFee M n r))

def bill (M : MM.Shapes) (n r l : ℕ) :=
  full M n r (Rapid.depth n) l (Rapid.bins n) (Rapid.length n)

section
variable (J : Rapid.Kit K r n N h k l) (M : MM.Shapes)

theorem closing_ticks : Ticks (Rapid.closeCode J M) (closing M n r h l) :=
  Ticks.pair (Ticks.seq (Ticks.build (Rapid.branchCode J))
    (SparseTime.phase_ticks J.trees M)) (Ticks.seq Ticks.atom Ticks.atom)

variable (hp : Ticks J.put.code
    (HalfTime.insert (Half.width r+Half.width r) h l k N))
include hp

theorem opening_ticks : Ticks (Rapid.beginCode J) (opening n r h l k N) :=
  Ticks.seq (Ticks.build (Rapid.setupCode J.trees.pos J.trees.size))
    (Ticks.seq (Ticks.pair Ticks.atom
      (Ticks.seq Ticks.atom (HalfTime.search_ticks J.blue J.put hp)))
      (Ticks.build (Rapid.patchCode J)))

theorem step_ticks : Ticks (Rapid.step J M) (step M n r h l k N) :=
  Ticks.branch (Ticks.build Rapid.testCode) (Ticks.seq Ticks.atom Ticks.atom)
    (Ticks.seq (Ticks.seq (Ticks.pair Ticks.atom (opening_ticks J hp)) (closing_ticks J M))
      Ticks.atom)

theorem loop_ticks : Ticks (Rapid.loopCode J M) (loop M n r h l k N) :=
  Ticks.repeatUntil Ticks.atom
    (Ticks.seq (Ticks.pair (Ticks.seq Ticks.atom Ticks.atom) Ticks.atom) (step_ticks J M hp))

theorem full_ticks : Ticks (Rapid.refineCode J M) (full M n r h l k N) :=
  Ticks.option
    (Ticks.seq (Ticks.pair Ticks.atom (Ticks.seq Ticks.atom
      (Ticks.build (Rapid.load J.trees.pos J.trees.size)))) (loop_ticks J M hp))
    Ticks.atom (Ticks.seq Ticks.atom (Ticks.build (Rapid.unload M J.trees.pos J.trees.size)))

end

theorem clock (M : MM.Shapes) (hr : 0 < r) (hn : r ≤ n) (l : ℕ) :
    Ticks (Rapid.refineCode (Rapid.device (K:=K) hr hn l) M) (bill M n r l) := by
  apply full_ticks
  exact HalfTime.inserter (Rapid.device (K:=K) hr hn l).blue _ _ (by omega) le_rfl (Rapid.length_le n)

end WLMI.ThreadBits.Digits.RapidTime
