import FastLDMI.Blocking.Pipe.Scalar.Simulation

/-! The closed physical cursor simulates every prefix of the credited driver, including requests and speculative reads after the first true output. -/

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

theorem desk_sim (w : Zone I X K) :
    Sim (credit w) (desk w) id (resolve w.H) (enough w) where
  need := by
    rintro x r u ⟨rfl,G,v⟩ h
    have k := raw_covered w v
    unfold report at k
    unfold credit dropB at h
    cases e : followB w.flag (restricted r.1.1 w.matrix) w.sources w.live w.plan r.1.2 with
    | give => rw [e] at h;contradiction
    | need g =>
      rw [e] at h k
      cases h
      have t : rawNext (w.granted r.1.1) r.2.2 r.1.2 = none := by
        cases e' : rawNext (w.granted r.1.1) r.2.2 r.1.2 <;> simp [e',relayOut,poll] at k ⊢
      refine ⟨fun z => acquire w.plan w.T r z,?_,?_⟩
      · simp only [desk,materialize,inspectB,t]
      intro z
      have a := v.access.local (mode:=w.flag) (c:=w.plan) (S:=w.sources) (L:=w.live)
      rw [a] at e
      have b := takeInput_eq (z:=z) e
      unfold enough acquire
      dsimp only [id_eq]
      rw [b]
      exact ⟨rfl,G,v.need e⟩
  give := by
    rintro x r ep s ⟨rfl,G,v⟩ h
    have k := raw_covered w v
    unfold report at k
    unfold credit dropB at h
    cases e : followB w.flag (restricted r.1.1 w.matrix) w.sources w.live w.plan r.1.2 with
    | need => rw [e] at h;contradiction
    | give y t =>
      rw [e] at h k
      cases h
      cases u : rawNext (w.granted r.1.1) r.2.2 r.1.2 with
      | none => rw [u] at k;contradiction
      | some m =>
        rcases m with ⟨a,d⟩
        rw [u] at k
        obtain ⟨rfl,rfl⟩ : relayPulse (resolve w.H) a = ep ∧ d = t := by
          simpa [relayOut,poll] using k
        let q := rawKeys (w.granted r.1.1) r.2 r.1.2
        refine ⟨a,((r.1.1,d),q),?_,rfl,rfl,expand G a.column,?_⟩
        · simp only [desk,materialize,inspectB,u,q]
        have a := v.access.local (mode:=w.flag) (c:=w.plan) (S:=w.sources) (L:=w.live)
        rw [a] at e
        have g := rawKeys_eq (w:=w.granted r.1.1) (cold:=r.2.1) (ps:=r.2.2) v.access
        have k' : q = metadata w.plan w.live w.matrix r.2.1 r.2.2 r.1.2 := g
        dsimp only
        rw [k']
        have y := v.give e
        exact y

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
