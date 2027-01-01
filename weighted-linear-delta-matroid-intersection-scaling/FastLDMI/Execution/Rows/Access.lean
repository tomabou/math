import FastLDMI.Execution.Rows.Create

/-! # One read or overwrite at an address in a fixed row -/

open LDMI
namespace FastLDMI.Global.Slate.Rows
open Pulse
noncomputable section

variable {V A : Type} {v : Axis V}

def get (a : Table v A) (i : V) (j : Fin (v.len+1)) : Pulse A := do
  let b ← Pulse.read a i
  Pulse.read b j

theorem get_exact (g : Index V A) (i : V) (j : Fin (v.len+1)) :
    get (limit v g) i j = Slate.find g i j.val := rfl

theorem get_cost (a : Table v A) (i : V) (j : Fin (v.len+1)) :
    (get a i j).time = 7 := rfl

variable [DecidableEq V]

def set (a : Table v A) (i : V) (j : Fin (v.len+1)) (x : A) : Pulse (Table v A) := do
  let b ← Pulse.read a i
  let t ← Pulse.put b j x
  Pulse.put a i t

theorem set_cost (a : Table v A) (i : V) (j : Fin (v.len+1)) (x : A) :
    (set a i j x).time = 13 := rfl

theorem set_exact (g : Index V A) (i : V) (j : Fin (v.len+1)) (x : A) :
    (set (limit v g) i j x).val = limit v (Slate.record g i j.val x).val ∧
    (set (limit v g) i j x).time = (Slate.record g i j.val x).time := by
  refine ⟨?_,rfl⟩
  funext a b
  change Function.update (limit v g) i (Function.update (limit v g i) j x) a b =
    Function.update g i (Function.update (g i) j.val x) a b.val
  by_cases h : a = i
  · subst a
    rw [Function.update_self,Function.update_self]
    by_cases k : b = j
    · subst b
      rw [Function.update_self,Function.update_self]
    · rw [Function.update_of_ne k,Function.update_of_ne (mt Fin.ext k)]
      rfl
  · rw [Function.update_of_ne h,Function.update_of_ne h]
    rfl

end
end FastLDMI.Global.Slate.Rows

