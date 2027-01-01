import FastLDMI.Execution.Subcall.Controls
import FastLDMI.Execution.Subcall.Attempt

/-! # Doubling by the executable header, guard and cap update -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Subcalls
open Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

namespace Trial
variable (w : Session A U V X) (d : Data (Fin n) I)

def round (q : Cap) (l : Tape) (g : ℕ) : Tape :=
  before d q ++ l ++ after g

theorem round_ticks (q : Cap) (l : Tape) (g : ℕ) :
    elapsed (round d q l g) = Doubling.overhead d q g + elapsed l := by
  rw [round,append,append,← before_after]
  omega

inductive Loop : A → Cap → A → Tape → Prop
  | done {x q y g l}
      (go : w.run (x,(header d q).value) (y,g) l) (ok : (success g).value = true) :
      Loop x q y (round d q l g)
  | more {x q v g l} {u : Cap} {y k}
      (go : w.run (x,(header d q).value) (v,g) l) (yes : (success g).value = false)
      (shift : (change d q g).value = (u.root,u.odd)) (tail : Loop v u y k) :
      Loop x q y (round d q l g ++ retry d q g ++ k)

def run : Routine A A := fun x y l => ∃ k, Loop w d x start y k ∧ l = setup ++ k ++ endTape

theorem cap_ext {q q' : Cap} (h : (q.root,q.odd) = (q'.root,q'.odd)) : q = q' := by
  obtain ⟨a,b⟩ := Prod.mk.inj h
  cases q
  cases q'
  simp only at a b
  subst_vars
  rfl

theorem Loop.single {w : Session A U V X} {d : Data (Fin n) I} {x y z : A}
    {q : Cap} {l k : Tape} (a : Loop w d x q y l) (b : Loop w d x q z k) :
    y = z ∧ l = k := by
  induction a generalizing z k with
  | done go stop =>
    cases b with
    | done e u =>
      obtain ⟨g,rfl⟩ := w.single go e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj g
      exact ⟨rfl,rfl⟩
    | more e u =>
      obtain ⟨g,_⟩ := w.single go e
      obtain ⟨_,rfl⟩ := Prod.mk.inj g
      simp [stop] at u
  | more go yes change tail ih =>
    cases b with
    | done e u =>
      obtain ⟨g,_⟩ := w.single go e
      obtain ⟨_,rfl⟩ := Prod.mk.inj g
      simp [yes] at u
    | more e u shift t =>
      obtain ⟨g,rfl⟩ := w.single go e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj g
      obtain rfl := cap_ext (change.symm.trans shift)
      obtain ⟨rfl,rfl⟩ := ih t
      exact ⟨rfl,rfl⟩

theorem single : Unique (run w d) := by
  rintro x y z l k ⟨i,a,h⟩ ⟨j,b,g⟩
  obtain ⟨rfl,rfl⟩ := a.single b
  exact ⟨rfl,h.trans g.symm⟩

end Trial

end
end FastLDMI.Subcalls
