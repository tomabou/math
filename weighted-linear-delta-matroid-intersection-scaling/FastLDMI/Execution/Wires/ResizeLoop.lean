import FastLDMI.Execution.Wires.ResizeStages

/-! # Reconstruction in both directions, including the chosen branch -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Wires
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic Listing
noncomputable section

set_option maxHeartbeats 390000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I S H : Type} {i m n r N u : ℕ}
    {k : X → CallTree.Payment}

namespace Resize
open Subcalls.Pages
variable {w : Pages A B C} {R D s p : ℕ} {y : B} {x : C}
    {l : Script (Page.Arg A B)}

theorem forward (e : Page.Walk w R D y s p x l) :
    (cycle w R D).Runs (s,y,p) x l := by
  induction e with
  | @done y s p v q go stop =>
    have a := expand_exact w R s p y
    rw [go] at a
    have b := guard_exact w R D s p y v (increase R s).value q
    rw [stop] at b
    rw [attempt_exact,go]
    exact .done a b (finish_exact _ _ _ _ _ _ _)
  | @more y s p v q x l go yes _ ih =>
    have a := expand_exact w R s p y
    rw [go] at a
    have b := guard_exact w R D s p y v (increase R s).value q
    rw [yes] at b
    rw [attempt_exact,go]
    exact .more a b (advance_exact _ _ _ _ _ _ _) ih

theorem backward {u : State B} (e : (cycle w R D).Runs u x l) :
    Page.Walk w R D u.2.1 u.1 u.2.2 x l := by
  induction e with
  | @done s h y a b t step test out =>
    rcases s with ⟨s,y,p⟩
    obtain ⟨rfl,rfl⟩ := step.single (expand_exact w R s p y)
    obtain ⟨stop,rfl⟩ := test.single (guard_exact w R D s p y _ _ _)
    obtain ⟨rfl,rfl⟩ := out.single (finish_exact w s p y _ _ _)
    rw [← attempt_exact]
    exact .done rfl stop.symm
  | @more s h z y a b u t step test next tail ih =>
    rcases s with ⟨s,y,p⟩
    obtain ⟨rfl,rfl⟩ := step.single (expand_exact w R s p y)
    obtain ⟨yes,rfl⟩ := test.single (guard_exact w R D s p y _ _ _)
    obtain ⟨rfl,rfl⟩ := next.single (advance_exact w s p y _ _ _)
    rw [← attempt_exact]
    exact .more rfl yes.symm ih

theorem exact_run {a : A × ℕ} :
    (program w R D).Runs a x l ↔ (Page.body w R D).run a x l := by
  rw [program,Driver.Runs]
  constructor
  · rintro ⟨s,u,v,h,g,rfl⟩
    obtain ⟨rfl,rfl⟩ := h.single (first_exact w a)
    exact ⟨v,backward g,rfl⟩
  · rintro ⟨v,h,rfl⟩
    exact ⟨_,_,v,first_exact w a,forward h,rfl⟩

end Resize

end
end FastLDMI.Wires
