import FastLDMI.Audit.Price.Keys
import FastLDMI.Audit.Whole.Order

/-! # The projections through the reduction tape preserve the request arguments -/

open LDMI
namespace FastLDMI.Audit.Price
open Envelope Reduction Reduction.Physical Whole
noncomputable section
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3600
set_option maxHeartbeats 850000

variable {K : Type}
open Scaling.DigitSteps

variable {A B C D E U V : Type} {o : LDMI.Ops U V} {m i : ℕ}
    {R : Solver m i K}

def select : Whole.Event R → Option (Origin m i K)
  | .reduction _ => none
  | .scaling b => key b

def control (l : Tape R) := l.filterMap select

theorem control_shell (R : Solver m i K) (l : List LDMI.Event) :
    control (shell R l) = [] := by
  induction l with
  | nil => rfl
  | cons _ _ h => exact h

theorem control_inner (l : Log R) :
    control (inner l) = keys l := by
  simp [control,inner,keys,List.filterMap_map,Function.comp_def,select]

theorem control_append (l s : Tape R) :
    control (l ++ s) = control l ++ control s := List.filterMap_append

theorem control_join (a : List LDMI.Event) (l : Tape R) (b : List LDMI.Event) :
    control (Whole.join a l b) = control l := by
  simp only [Whole.join,control_append,control_shell,List.nil_append,List.append_nil]

theorem control_splice {f : A → E × B} {g : E × C → D}
    {p : LDMI.Code o f} {q : LDMI.Code o g} {r : Route R B C}
    {u : A} {w : D} {l : Tape R} (h : splice p q r u w l) :
    ∃ a z i, p.Exec u a ∧ r a.value.2 z i ∧ control l = control i := by
  obtain ⟨a,z,i,_,t,e,_,_,rfl⟩ := h
  exact ⟨a,z,i,t,e,control_join _ _ _⟩

theorem control_one {r : Route R (ℚ × A) B} {u : A} {v : B} {l : Tape R}
    (h : withOne r u v l) : ∃ i, r (1,u) v i ∧ control l = control i := by
  obtain ⟨i,e,rfl⟩ := h
  have z : ((eval (Reduction.Signed.one A) u).value.1 : ℚ) = 1 := by
    rw [(eval_spec _ _).1]
    exact Int.cast_one
  rw [z] at e
  refine ⟨i,e,?_⟩
  rw [control_append,control_inner,keys_append,keys_embed]
  rfl

end
end FastLDMI.Audit.Price
