import FastLDMI.Execution.Direct.Device
import FastLDMI.Execution.Listing.Invoice

/-! # The entire code table, including repeat calls to the same address -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Wires
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic Listing
noncomputable section

set_option maxHeartbeats 390000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I S H : Type} {i m n r N u : ℕ}
    {k : X → CallTree.Payment}

def compiled (s : Slot) : Direct.Device s.body.act s.Source s.Target :=
  Direct.lowerDriver (build s.site.code)

/-- A service instance specifies its input, output and the relation
it implements. No cost or candidate trace is read from that instance. -/
def Serves (s : Slot) (j : CallTree.Job) (u : s.Operands) : Prop :=
  ∃ x y, s.atIO x y = target j ∧ (compiled s).Runs x y u

theorem serves_iff {s : Slot} {j : CallTree.Job} {u : s.Operands} :
    Serves s j u ↔ s.Exec j u := by
  unfold Serves Slot.Exec compiled Slot.body
  simp only [Direct.exact_device,build_exact]

structure Implements (s : Slot) : Prop where
  exact : ∀ x y t, s.op x y t ↔ ∃ u, (compiled s).Runs x y u ∧ t = cost s.body.act u
  single : ∀ ⦃x y z l r⦄, (compiled s).Runs x y l → (compiled s).Runs x z r → y = z ∧ l = r

theorem implements (s : Slot) : Implements s :=
  ⟨Direct.service_exact s.site,fun _ _ _ _ _ u v =>
    Driver.Runs.single (Direct.exact_device.mp u) (Direct.exact_device.mp v)⟩

open CallTree

variable [Field K] [DecidableEq K] {p : Bank m i K} {b : Book p}
    {j : Job} {l : List Token} {z : Listing.Label i}
    {e : Boundary.Op m i K} {v : Boundary.Stream m i K} {q : ProgramList b}
    {w : List Piece}

theorem emit_cost (b : Book p) (z : Listing.Label i) (u : (atLabel b z).Operands) :
    time (emit b z u) = cost (atLabel b z).body.act u := by
  rw [time_eq,lower_emit,clock_map,projected]
  rfl

theorem paid {u : (atLabel b z).Operands} (d : Serves (atLabel b z) j u) :
    cost (atLabel b z).body.act u = j.ticks := by
  rw [← emit_cost]
  exact paid_emit (serves_iff.mp d)

theorem serve_unique {s : Slot} {u v : s.Operands} (d : Serves s j u)
    (e : Serves s j v) : u = v :=
  (serves_iff.mp d).unique (serves_iff.mp e)

end
end FastLDMI.Wires
