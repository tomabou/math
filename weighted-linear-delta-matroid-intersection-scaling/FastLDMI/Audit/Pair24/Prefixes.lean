import FastLDMI.Audit.Pair24.Positions

/-! # Exact charges up to any original instruction boundary -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.ChargePairs
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open ServiceSteps
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 440000
set_option linter.unusedSectionVars false

open Audit.ListingErase Reduction.Physical
variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {a : IntegerAlgorithm} {test : ZeroOracle z}
    {J : IntegerInput n x y K} {s t : LDMI.Result n x y}
    {r : ExecutionLog a test n x y} {q : Roster.Transcript n x y K}

variable {w : List (Recording.Datum K)} {u v : List Token}
    {l : List (Detail n x y K)}

/-- Savings apply at the affected instruction. Even an interrupted sequence
ending at a block boundary has no charge deferred to a later block. -/
theorem Positions.cut (h : Positions a test n x y w u v l) (m : ℕ) :
    ((replay a test n x y (code (l.take m))).map ticks).sum +
      Movement.difference (v.take m) (u.take m) = Movement.time (u.take m) := by
  induction h generalizing m with
  | nil => simp [ServiceSteps.code,replay,Movement.difference,Movement.time]
  | @cons d i j b w u v l p _ ih =>
    cases m with
    | zero => simp [ServiceSteps.code,replay,Movement.difference,Movement.time]
    | succ m =>
      simp only [List.take_succ_cons]
      change ((replay a test n x y (b.code ++ code (l.take m))).map ticks).sum +
        (i.ticks-j.ticks + Movement.difference (v.take m) (u.take m)) =
        i.ticks + Movement.time (u.take m)
      have a₁ := p.closed
      have b₁ := ih m
      rw [costs,List.map_append,List.sum_append,Nat.add_add_add_comm]
      rw [costs] at a₁ b₁
      rw [a₁,b₁]

theorem partial_bill (h : Positions a test n x y w u v l) (m : ℕ) :
    let o := code (l.take m)
    ((primitives o).length + namedBill a test n x y o) +
      Movement.difference (v.take m) (u.take m) = ((u.map Token.ticks).take m).sum := by
  have g := h.cut m
  rw [(replay_exact a test n x y _).total] at g
  rw [← List.map_take]
  exact g

end
end FastLDMI.ChargePairs
