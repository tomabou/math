import FastLDMI.Blocking.Pipe.Tier.LiteDeskLine

/-! The sealed desk has exactly the same local response, witnesses, and amortized transfer as the ideal station. -/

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

open Station

def desk_ok (b : Stage w rq) (h : block w.H A = w.diag) :
    Realizes b.area w.matrix ((device b).controller (rated b)) (deskChip b A) where
  mark := Station.mark b
  valid C E s y := Authorized w rq C E s ∧ y = sealed s
  grow l r a := ⟨a.1.more l r,a.2⟩
  wait := by
    rintro C E M s _ g _ l ⟨v,rfl⟩ t
    have ht : (outbound b s).value.1 = none := (Device.request t).1
    simp only [desk_poll b h l v,ht,idle_stroke b ht]
    rfl
  need := by
    rintro C E M s _ g x _ _ _ ⟨v,rfl⟩ t ⟨rfl,z⟩
    change Station.Cleared w C x at z
    dsimp only
    rw [desk_read]
    refine ⟨⟨v.need b t z,?_⟩,rfl,rfl,Credit.receive _ _ (Credit.charged_desk b) s x⟩
    exact congrArg sealed ((Device.request t).2 x)
  give := by
    rintro C E M s _ e r c l ⟨v,rfl⟩ t
    refine ⟨_,sealed r,?_,outgoing b v c t,⟨v.give b t,rfl⟩,?_⟩
    swap
    · have d := Credit.transfer _ _ (Credit.charged_desk b) t
      exact d
    have ht : (outbound b s).value.1 = some (e,r) := Device.announce t
    simp only [desk_poll b h l v,ht]
    rfl
  one := one_mark b


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

