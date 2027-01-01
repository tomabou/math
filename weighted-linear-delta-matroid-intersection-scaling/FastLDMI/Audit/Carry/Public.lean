import FastLDMI.Audit.Carry.Forest

/-! # The ordered request trace of the selected program -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Audit.Carry
open Global Global.Action Numeric Numeric.Entry CallTree
noncomputable section
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3600
set_option maxHeartbeats 250000

open Envelope Reduction Reduction.Physical
variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {P : Program} {test : ZeroOracle z} {J : IntegerInput n x y K}
    {s : LDMI.Result n x y} {f : P.Calls test n x y}

theorem routed (a : P.routed test J s f) :
    letI := test.equality
    ∀ {G}, Policies G (P.selected K n x y).high →
      ∀ u ∈ Console.route P f, Good G u := by
  letI := test.equality
  intro G w
  exact activities (p:=P.selected K n x y) (n:=n) (x:=x) (y:=y)
    (h:=Console.height P n x y) w (f:=f) a

theorem command (a : P.routed test J s f) :
    letI := test.equality
    ∀ {G}, Policies G (P.selected K n x y).high →
      ∀ {B r q v}, Console.Activity.command B r q v ∈ Console.route P f → Safe G r ∧ Safe G v := by
  letI := test.equality
  intro G w B r q v d
  exact routed a w _ d


end
end FastLDMI.Audit.Carry
