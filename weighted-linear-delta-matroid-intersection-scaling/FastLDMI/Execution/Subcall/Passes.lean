import FastLDMI.Execution.Subcall.Margin

/-! # Iteration by an observed Boolean, with no clock argument -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Subcalls
open Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

namespace Pages
variable (w : Pages A B C) (R D : ℕ)

inductive Pass : B → ℕ → ℕ → C → Tape → Prop
  | done {y s p v q} (go : (w.walk R s y).val = (v,q))
      (stop : (decideNext R D p q).value = false) :
      Pass y s p (w.flush s p v).val (w.checkTape R D s p y ++ w.commitTape s p v)
  | more {y s p v q x l} (go : (w.walk R s y).val = (v,q))
      (yes : (decideNext R D p q).value = true)
      (tail : Pass v (increase R s).value q x l) :
      Pass y s p x (w.checkTape R D s p y ++ again ++ l)

def run : Routine (A × ℕ) C :=
  fun a x l => ∃ t,
    Pass w R D (w.boot a).val.1 (width a.2).value (w.boot a).val.2 x t ∧
    l = w.openTape a ++ t

variable {w R D}
variable {y : B} {s p : ℕ} {x z : C} {l k : Tape}

theorem agree {a b : B} {u v : ℕ} (h : (a,u) = (b,v)) :
    a = b ∧ u = v := Prod.mk.inj h

theorem Pass.single (a : Pass w R D y s p x l) (b : Pass w R D y s p z k) :
    x = z ∧ l = k := by
  induction a generalizing z k with
  | done go stop =>
    cases b with
    | done e w =>
      obtain ⟨rfl,rfl⟩ := agree (go.symm.trans e)
      exact ⟨rfl,rfl⟩
    | more e w =>
      obtain ⟨rfl,rfl⟩ := agree (go.symm.trans e)
      simp [stop] at w
  | more go yes t ih =>
    cases b with
    | done e w =>
      obtain ⟨rfl,rfl⟩ := agree (go.symm.trans e)
      simp [yes] at w
    | more e w' u =>
      obtain ⟨rfl,rfl⟩ := agree (go.symm.trans e)
      obtain ⟨rfl,rfl⟩ := ih u
      exact ⟨rfl,rfl⟩

theorem single (w : Pages A B C) (R D : ℕ) : Unique (w.run R D) := by
  rintro x y z l k ⟨_,a,rfl⟩ ⟨_,b,rfl⟩
  obtain ⟨rfl,rfl⟩ := a.single b
  exact ⟨rfl,rfl⟩

end Pages

end
end FastLDMI.Subcalls
