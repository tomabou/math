import FastLDMI.Audit.MutableLease.Observe

/-! # Complete price decomposition for every duel log -/

open LDMI
namespace FastLDMI.Audit.MutableLease
open Blocking.Route.Pipe Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Steps Micro
noncomputable section
set_option maxHeartbeats 140000

open Blocking.Route Blocking.Route.Pipe.Memo.Conveyor
open Control
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] (w : Zone I X K)
local notation "Bk" => CacheBook I X K
local notation "Fd" => ForkData I X K
local notation "Si" => Sides I
local notation "Pick" => Bk × Reply I K


set_option maxRecDepth 2900
theorem restore (ψ : I → I) (d : DuelLog I X K) (m : Bk) (s : Si) :
    Invoice w (observe w ψ d m s) (duelMachine w ψ d m s) := by
  induction d generalizing m s with
  | same => exact no_edits w _
  | empty => exact no_edits w _
  | proxy => exact no_edits w _
  | flat a b u d =>
    obtain ⟨v,e⟩ := frame_exact w b s u d m
    rw [observe,duelMachine]
    simp only [Invoice,v]
    exact ⟨by trivial,by omega⟩
  | early a b f d ih =>
    obtain ⟨v,e⟩ := ih (borrow w m f).value (firstSides w ψ f s).value
    rw [observe,duelMachine]
    simp only [Invoice,Ticket.issue,(loan_exact w m f).1,v,cons_spent,Ticket.exec]
    exact ⟨by trivial,by omega⟩
  | again a b f d n ih jh =>
    let t := duelMachine w ψ d (borrow w m f).value (firstSides w ψ f s).value
    obtain ⟨v,e⟩ := ih (borrow w m f).value (firstSides w ψ f s).value
    obtain ⟨p,z⟩ := jh t.value.1 (f.second s (failureOf t.value))
    dsimp only [t] at p z
    rw [observe,duelMachine]
    simp only [Invoice,Ticket.issue,(loan_exact w m f).1,v,p,cons_spent,Ticket.exec,append_spent]
    exact ⟨by trivial,by omega⟩

end
end FastLDMI.Audit.MutableLease
