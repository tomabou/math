import FastLDMI.Execution.Subcall.Operations

/-! # Replacing both service and method instructions in order -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Subcalls
open Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

variable [Field K] [DecidableEq K] {p : Bank m i K} {b : Book p}
  {e : Boundary.Op m i K} {t : Boundary.Stream m i K} {l : List Token}
  {w : List CallTree.Piece}

def inlineLine (p : Bank m i K) : Boundary.Line m i K → Token
  | .unit u => .localStep u
  | .method g => .expr (Boundary.run p g)

inductive Detail (b : Book p) : Boundary.Op m i K → List Token → Prop
  | outer (x) : Detail b (.basic x) [.outer x]
  | localRun (y) : Detail b (.instruction y) [inlineLine p y]
  | serve {j r} (h : b.Receipt j r) : Detail b (.service j) (r.map token)

theorem detail (b : Book p) (e : Boundary.Op m i K)
    (h : ∀ j, Boundary.call e = some j → CallTree.Service p j.op) :
    ∃ l, Detail b e l := by
  cases e with
  | basic x => exact ⟨_,.outer x⟩
  | instruction y => exact ⟨_,.localRun y⟩
  | service j =>
    obtain ⟨_,v⟩ := b.receipt _ (h j rfl)
    exact ⟨_,.serve v⟩

theorem Detail.clock (h : Detail b e l) :
    Subcalls.clock l = Boundary.cost p e := by
  cases h with
  | outer => rfl
  | localRun y => cases y <;> rfl
  | serve z => exact (clock_map _).trans z.time

theorem Detail.external (h : Detail b e l) :
    l.filterMap Token.external = (Boundary.basic e).toList := by
  cases h with
  | outer => rfl
  | localRun y => cases y <;> rfl
  | serve => exact external_map _

theorem Detail.service {j : CallTree.Job} (h : Detail b (.service j) l) :
    ∃ r, b.Receipt j r ∧ l = r.map token := by
  cases h with
  | serve z => exact ⟨_,z,rfl⟩

end
end FastLDMI.Subcalls
