import WLMI.Transfer.MoveValue
import WLMI.Language.Instructions

/-! # Each scalar instruction commutes with an embedding into a larger field -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Twin
open Model
variable {F : Type u} {K : Type v}

namespace Value
variable (f : F → K) (x : Value F)

theorem fst_change : (change f x).fst = change f x.fst := by
  cases x <;> rfl

theorem snd_change : (change f x).snd = change f x.snd := by
  cases x <;> rfl

theorem natural_change : (change f x).natural = x.natural := by
  cases x <;> rfl

theorem integer_change : (change f x).integer = x.integer := by
  cases x <;> rfl

theorem weight_change : (change f x).weight = x.weight := by
  cases x <;> rfl

theorem flag_change : (change f x).flag = x.flag := by
  cases x <;> rfl

theorem items_change : (change f x).items = x.items.map (change f) := by
  cases x <;> simp [change,items,changeStack_eq]

theorem out_change : (change f x).out = x.out.map (change f) (change f) := by
  cases x <;> rfl

theorem maybe_change : (change f x).maybe = x.maybe.map (change f) := by
  cases x <;> rfl

theorem read_change (i : ℕ) :
    (change f x).read i = change f (x.read i) := by
  cases x <;> try rfl
  simp only [change,read]
  split <;> rfl

theorem pop_change (s : List (Value F)) :
    pop (s.map (change f)) = change f (pop s) := by
  cases s <;> simp [pop,change,changeStack_eq]

theorem opt_change (o : Option (Value F)) :
    ofOption (o.map (change f)) = change f (ofOption o) := by
  cases o <;> rfl

theorem scalar_change [Field F] [Field K] (g : F →+* K) (x : Value F) :
    (change g x).scalar = g x.scalar := by
  cases x <;> simp [scalar,change]

end Value

open Value

theorem Instruction.change_apply [Field F] [Field K] [DecidableEq F] [DecidableEq K]
    (g : F →+* K) (u : Instruction) (x : Value F) :
    u.apply (Value.change g x) = Value.change g (u.apply x) := by
  cases u <;> simp only [Instruction.apply,fst_change,snd_change,natural_change,
    weight_change,integer_change,scalar_change,items_change,read_change,pop_change,
    map_zero,map_one,map_add,map_sub,map_mul,map_inv₀,map_eq_zero,Value.change,changeStack_eq]
  all_goals first | rfl | split <;> rfl

end WLMI.Twin
