import FastLDMI.Execution.Subcall.Passes

/-! # Lifting the entire growth loop without inserting an external duration -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Subcalls
open Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

namespace Pages
open Margin
variable {w : Pages A B C} {R D s p q t a : ℕ}
  {y v : B} {x : C} {l : Tape}

theorem expanded (d : w.tasks.expand (y,(step R s).out) (v,q) a) :
    (w.walk R s y).val = (v,q) ∧ (w.walk R s y).time = a := by
  rw [walk,increase_value]
  exact d

theorem step_cost (e : (w.walk R s y).val = (v,q)) :
    elapsed (w.checkTape R D s p y) =
      checkCost R D s p q + (w.walk R s y).time := by
  rw [check_ticks,e]

theorem replay (h : Margin.Loop w.tasks R D y s p x t) :
    ∃ l, Pass w R D y s p x l ∧ t = elapsed l := by
  induction h with
  | @last y s p v q a x c go stop commit =>
    obtain ⟨r,u⟩ := expanded (w:=w) (R:=R) (s:=s) go
    have d : (w.flush s p v).val = x ∧ (w.flush s p v).time = c := commit
    refine ⟨_,d.1 ▸ Pass.done (R:=R) (D:=D) (s:=s) (p:=p) r ((decide_value ..).trans stop),?_⟩
    rw [append,step_cost r,commit_ticks,u,d.2]
    omega
  | @more y s p v q a x c go yes tail ih =>
    obtain ⟨r,u⟩ := expanded (w:=w) (R:=R) (s:=s) go
    obtain ⟨l,d,rfl⟩ := ih
    rw [← increase_value] at d
    refine ⟨_,Pass.more r ((decide_value ..).trans yes) d,?_⟩
    rw [append,append,step_cost r,again_ticks,u]

theorem expand_back (e : (w.walk R s y).val = (v,q)) :
    w.tasks.expand (y,(step R s).out) (v,q) (w.walk R s y).time := by
  rw [← increase_value]
  exact ⟨e,rfl⟩

theorem Pass.original (h : Pass w R D y s p x l) :
    Margin.Loop w.tasks R D y s p x (elapsed l) := by
  induction h with
  | done go stop =>
    rw [append,step_cost go,commit_ticks,← Nat.add_assoc]
    exact .last (expand_back go) ((decide_value ..).symm.trans stop) ⟨rfl,rfl⟩
  | more go yes tail ih =>
    rw [append,append,step_cost go,again_ticks]
    rw [increase_value] at ih
    exact .more (expand_back go) ((decide_value ..).symm.trans yes) ih

end Pages

end
end FastLDMI.Subcalls
