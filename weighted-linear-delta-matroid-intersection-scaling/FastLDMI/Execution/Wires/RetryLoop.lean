import FastLDMI.Execution.Wires.RetryStep

/-! # The raw two-scalar loop executes every certified batch -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Wires
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic Listing
noncomputable section

set_option maxHeartbeats 390000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I S H : Type} {i m n r N u : ℕ}
    {k : X → CallTree.Payment}

namespace Retry
open Subcalls.Trial

variable {w : Session A U V X} {d : Data (Fin n) I} {x : A} {q : Cap}
    {y : A} {l : Script (Demand.Arg A U V X)}

theorem forward (e : Demand.Batch w d x q y l) :
    (cycle w d).Runs (x,q.root,q.odd) y (l ++ Demand.successOps) := by
  induction e with
  | @done x q y g l go ok =>
    have b := guard_exact w d x q y g
    rw [ok] at b
    have e := Loop.Runs.done (c := cycle w d) (step_exact go) b (finish_exact _ _ _ _ _ _)
    rwa [round_exact] at e
  | @more x q v g l u y k go yes shift _ ih =>
    have b := guard_exact w d x q v g
    rw [yes] at b
    have a := advance_exact w d x q v g
    rw [shift] at a
    have e := Loop.Runs.more (c := cycle w d) (step_exact go) b a ih
    rwa [round_exact,← List.append_assoc] at e

theorem backward {s : State A} (e : (cycle w d).Runs s y l) :
    ∀ x q, s = (x,Cap.root q,q.odd) →
      ∃ t, Demand.Batch w d x q y t ∧ l = t ++ Demand.successOps := by
  induction e with
  | @done s h y a b t step test out =>
    intro x q eq
    subst s
    obtain ⟨y,g,l,c,rfl,rfl⟩ := step_invert (q := q) step
    obtain ⟨ok,rfl⟩ := (guard_exact w d x q y g).single test
    obtain ⟨rfl,rfl⟩ := out.single (finish_exact w d x q y g)
    exact ⟨_,.done c ok,by rw [round_exact]⟩
  | @more s h z y a b u t step test next tail ih =>
    intro x q eq
    subst s
    obtain ⟨v,g,l,c,rfl,rfl⟩ := step_invert (q := q) step
    obtain ⟨retry,rfl⟩ := (guard_exact w d x q v g).single test
    obtain ⟨rfl,rfl⟩ := next.single (advance_exact w d x q v g)
    obtain ⟨m,j,rfl⟩ := ih v (Chart.afterCap q g) (by rw [change_value])
    exact ⟨_,.more c retry (change_value d q g) j,by rw [round_exact,← List.append_assoc]⟩

theorem exact_run :
    (program w d).Runs x y l ↔ (Demand.body w d).run x y l := by
  rw [program,Driver.Runs]
  constructor
  · rintro ⟨s,u,v,h,t,rfl⟩
    obtain ⟨rfl,rfl⟩ := h.single (first_exact w x)
    obtain ⟨m,j,rfl⟩ := backward t x start rfl
    exact ⟨m,j,(List.append_assoc _ _ _).symm⟩
  · rintro ⟨k,h,rfl⟩
    exact ⟨_,_,_,first_exact w x,forward h,List.append_assoc _ _ _⟩

end Retry

end
end FastLDMI.Wires
