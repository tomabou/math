import FastLDMI.Blocking.Pipe.Tier.HandlePath

/-! The result pointer comes from the input bids and is therefore resident. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
set_option synthInstance.maxSize 1800

variable {I X K U D : Type} [LinearOrder I] [LinearOrder X]
    {d : Arms.Dag.Order X} {q : Room d} {L H T : Finset I}
    {i j : I} {a b c : X} {n m : ℕ}
    {R S Y Z : Type} {x : I → U} {A : I → I → U}

variable [Fintype I] [Field K] [DecidableEq K] {o : Arms.Dag.Order I}
namespace Tagged
open Chord
variable {p : Access I K} {B : I → I → K}

private theorem selected {x : Bid D I U × LayoutPlan I U} (bs : List (Bid D I U))
    (xs : List (Ack I U)) (a : (Wire.inspect bs xs).value = some x) :
    x.1 ∈ bs := by
  induction bs generalizing xs with
  | nil => simp [Wire.inspect] at a
  | cons b bs ih =>
    cases xs with
    | nil => simp [Wire.inspect] at a
    | cons v xs =>
      cases v with
      | loss => exact List.mem_cons.mpr (.inr (ih xs a))
      | win =>
        simp only [Wire.inspect,Option.some.injEq] at a
        subst x
        exact List.mem_cons_self

def Resident (b : Lite.Chart D I (Address I K)) : Prop :=
  ∀ x, b.selection = some x → ∃ y : Bid D I K, x.1 = (stored I K).bid y

theorem resident [Fintype X] (w : Zone I X K) (q : Room w.plan.slot) (hs : List (Finset I))
    (bs : List (Bid D I K)) (u : Compact I X K) :
    Resident (rebuild w q hs bs u).value := by
  intro x h
  simp only [rebuild,direct,compile,conclude] at h
  have e {α : Panel I} (a : Pick D I (Address I K)) :
      (finish α a).value.selection = a := by
    cases a <;> rfl
  rw [e] at h
  obtain ⟨y,_,eq⟩ := List.mem_map.mp (selected _ _ h)
  exact ⟨y,eq.symm⟩

end Tagged

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire

