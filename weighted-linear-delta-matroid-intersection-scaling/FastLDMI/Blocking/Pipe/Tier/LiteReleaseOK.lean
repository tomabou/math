import FastLDMI.Blocking.Pipe.Tier.LiteReleaseRead

/-! The delayed release chip implements the exact erase and second reservation at the stated boundary. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
open Flow
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {A : I → I → K} {d : Arms.Dag.Order X}
    {w : Zone I X K} {rq : Room w.plan.slot} {q : Room d}
    {C E : Finset I} {D : Type}
namespace Hardware

def post_two_ok (b : Stage w rq) :
    Realizes b.area w.matrix (release b) (postTwo b) where
  mark _ := []
  valid C _ := Option.Rel (DueRight w C)
  grow := by
    intro C E C' E' s z u _ a
    cases a with
    | none => exact .none
    | some a => exact .some ⟨a.1.more u,a.2⟩
  wait := by
    intro C E M x y k _ _ h t
    cases h <;> cases t
    rfl
  need := by
    intro C E M x y k u v _ j h t a
    cases h <;> cases t
    obtain ⟨m,n⟩ := hand_ok b j a
    exact ⟨.some m,rfl,n,Credit.neutral ..⟩
  give := by
    intro C E M x y e r h _ m t
    cases m with
    | none => contradiction
    | @some i j l =>
      cases t
      obtain ⟨k,z⟩ := after_hand l h
      refine ⟨⟨some j,postB w.plan w.T j.body,false⟩,none,rfl,⟨k,rfl,.some ?_⟩,.none,
        Credit.neutral ..⟩
      rw [←Station.expand_billed]
      exact z
  one _ := Nat.zero_le _


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

