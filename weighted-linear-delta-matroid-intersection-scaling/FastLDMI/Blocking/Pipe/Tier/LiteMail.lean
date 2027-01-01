import FastLDMI.Blocking.Pipe.Tier.LiteDeferred

/-! Derive the deferred read certificate directly from every emitting instruction, including speculative ones. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {q : Room d} {s : Domain I} {D P Q R J : Type}
    {p : Driver I P Q R} {st : R} {g : P → R} {r : R} {ep : Pulse I Q}

open Flow
variable {rq : Room w.plan.slot} {σ : X → X} {l : Packet I X K} {sl : Lane I K}
    {f₀ : Face I X K} {ctx : TrailB I X K} {h₀ : Hook I X K}
    {M M₁ : ActiveTape X I K} {s₀ : TaskB I X K} {src dst : Cursor I X K}
    {p₀ : Physical I X K} {msg : Mail X I K} {tk : Chit I X K}
    {cell : Shipment I X K} {cold : X → Option I} {ps : List (Option I)}
    {μ : List X} {j₀ : Pulse I (Mail X I K)}










variable {l₀ : Locker q I K} {l₁ : Locker rq I K}
    {slot : Station rq I K} {tag₀ : Option X} {sk : Bool} {loan : Option (X × X)}
    {b₀ : Stage w rq} {t₀ : Duty I X K} {gear : Gear I X K}
variable {G C E C₁ E₁ : Finset I} {κ κ₁ : Option I}
    {st₁ : Station rq I K} {p₁ : Physical I X K}
    {u₁ : Locker rq I K} {m₀ : Station.Inbox I K}
namespace Station

theorem raw_mail (h : rawNext w ps src = some (j₀,dst)) (l : msg ∈ j₀.message) :
    ∃ p m sk e tag x hook, src = .walk p m sk e tag x hook ∧ msg = rawMail m e tag x := by
  cases src <;> simp only [rawNext] at h
  all_goals try contradiction
  all_goals try (cases h;contradiction)
  next =>
    unfold dispatchWalk at h
    dsimp only at h
    split at h
    · cases h
      exact ⟨_,_,_,_,_,_,_,rfl,(Option.mem_def.mp l).symm |> Option.some.inj⟩
    cases h
    contradiction

theorem Authorized.mail (b : Stage w rq) (u : Authorized w rq C E slot) (f : C ⊆ E)
    (h : (device b).driver slot = .give j₀ st₁) (k : msg ∈ j₀.message) :
    Terms w E msg (slot.pending.headD none) (slot.cold msg.anchor) := by
  obtain ⟨p,G,y,g,v,m⟩ := u
  have a := result_sent b y
  have d := Device.announce h
  simp only [device,outbound] at d
  cases e : sent b slot with
  | none => rw [e] at d;contradiction
  | some r =>
    rw [e] at d
    simp only at d
    cases d
    rw [e] at a
    obtain ⟨z,t,_⟩ := a
    obtain ⟨q,l,o,e',i,x,h',n,rfl⟩ := raw_mail t k
    obtain ⟨_,u,j,rfl⟩ := y
    simp only [encode]
    unfold Leased at g
    have m' := g.memory
    rw [n] at m'
    exact Station.terms (w:=w) (t₀:=Duty.pack w.H q) (h₀:=h') (sk:=o)
      (e:=e') (x:=x) (v.trans f) m m' rfl


end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

