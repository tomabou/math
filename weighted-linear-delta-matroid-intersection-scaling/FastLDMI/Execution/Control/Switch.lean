import FastLDMI.Execution.Control.Products
import FastLDMI.Blocking.Pipe.Wide.Switch

/-! The actual two-way selector evaluates the powers 40 and 7. Its sole comparison receives their scalar outputs. -/

namespace FastLDMI.Steps.Arithmetic
open MM Blocking.Route.Pipe.Memo.Conveyor.Scalar Blocking.Tree
variable {A : Type} {n b a i j t u v k D N R L M Q r G d x p : ℕ}

open Tier.Wide.Combined

def invoke2 (x y : ℕ) : Sheet :=
  [(.load,[x]),(.load,[y]),(.store,[x]),(.store,[y]),(.jump,[])]

def switchRun (n G : ℕ) : Calc Bool :=
  let a := powerRun G 40
  let c := powerRun n 7
  ⟨decide (a.value ≤ c.value),invoke2 G 40 ++ a.record ++ invoke2 n 7 ++ c.record ++
    [(.compare,[a.value,c.value]),(.load,[]),(.store,[]),(.jump,[])]⟩

theorem switch_agrees (n G : ℕ) : (switchRun n G).Agrees (tested.run n G) := by
  simp [Calc.Agrees,switchRun,invoke2,tested,small,(power_agrees _ _).1,
    (power_agrees _ _).2,Control.callWith,Control.fields,Control.sendArgs,Control.produce,
    Control.returnArgs,Control.fetch1,Control.store1,Control.pass1,Control.test1]
  omega

theorem switch_within (h : 0 < n) (l : G ≤ n) :
    Within (40+n^40) (switchRun n G).record := by
  let b := 40+n^40
  have m : 40 ≤ b := Nat.le_add_right _ _
  have a : n^40 ≤ b := Nat.le_add_left _ _
  have c : n ≤ b := (Nat.le_self_pow (by decide : 40 ≠ 0) _).trans a
  have d : G^40 ≤ b := (Nat.pow_le_pow_left l 40).trans a
  have e : n^7 ≤ b := (Nat.pow_le_pow_right h (by decide : 7 ≤ 40)).trans a
  change Within b _
  simp only [switchRun,within_join]
  refine ⟨⟨⟨⟨?_,power_within h l le_rfl m a⟩,?_⟩,
    power_within h le_rfl (by decide) m a⟩,?_⟩
  all_goals simp [Within,invoke2,power_value];omega

end FastLDMI.Steps.Arithmetic
