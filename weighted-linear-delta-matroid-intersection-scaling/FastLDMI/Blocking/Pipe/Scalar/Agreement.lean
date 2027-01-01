import FastLDMI.Blocking.Pipe.Scalar.Checkpoint

/-! Simulation of local polls. Replacing an already-granted matrix by its guarded memory view and a deferred walk row by its tile preserves the comparison result. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}



local notation "Ta" => ActiveTape X I K
local notation "Cu" => Cursor I X K
local notation "Tb" => TaskB I X K
local notation "Fa" => Face I X K
local notation "Pt" => Packet I X K
local notation "Ln" => Lane I K
local notation "Mt" => Mail X I K
local notation "Cl" => X → Option I
local notation "Pl" => List (Option I)

variable {src dst : Cursor I X K} {s₀ s₁ : ActiveTape X I K} {q₀ q₁ : TaskB I X K}
    {cold : X → Option I} {ps : List (Option I)} {G : Finset I}
    {ep : Pulse I (Mail X I K)} {tk : Chit I X K} {z : Shipment I X K}
    {r : Physical I X K}

def relayPulse (f : P → Q) (e : Pulse I P) : Pulse I Q :=
  ⟨e.message.map f,e.column,e.whole⟩

def relayOut (f : P → Q) (g : R → J) (y : Output I P R) : Output I Q J :=
  y.map fun r => (relayPulse f r.1,g r.2)

@[simp] theorem sameBill (g : P → Q) (u : Pulse I P) : (relayPulse g u).bill = u.bill :=
  rfl

theorem rawKeys_eq (u : Watch w.T w.H w.matrix w.stock src) :
    rawKeys w (cold,ps) src = metadata w.plan w.live w.matrix cold ps src := by
  cases src with
  | branch q m k =>
    obtain ⟨_,φ,_,v⟩ := u
    obtain ⟨⟨d,t,_⟩,_,_⟩ := v.grow inter_subset_left
    subst φ
    cases q with
    | mk φ f h =>
      cases f with
      | root => rfl
      | inner l a =>
        have b : Armed w.T φ w.stock l := t
        simp [rawKeys,metadata,branchBits,Zone.paid,restricted_in b.peer]
  | _ => rfl

theorem rawNext_eq (u : Provisioned w.plan w.T w.matrix w.stock G cold ps src) :
    relayOut (resolve w.H) id (rawNext w ps src) =
      report (followB w.flag w.paid w.sources w.live w.plan) src := by
  cases src with
  | branch | flat =>
    simp [report,followB,rawNext,poll,relayOut,relayPulse,spend,Zone.H]
  | walk q m sk e t x h =>
    have d := u.memory
    cases ps with
    | nil => exact False.elim d
    | cons a ps =>
      obtain ⟨_,_,_,v,_⟩ := d
      have g := v.scan (m:=m) (e:=e) u.diag
      simp only [report,followB,rawNext,dispatchWalk,descent,List.headD_cons,g]
      cases (w.plan.deck m e).scan m.book x <;> rfl
  | _ => rfl

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
