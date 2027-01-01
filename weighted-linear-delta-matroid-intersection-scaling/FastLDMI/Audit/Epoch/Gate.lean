import FastLDMI.Audit.Epoch.Signals

/-! A credit controller reads its old stock only. New outgoing requests can
back delayed handles but cannot enlarge the readable stock in this pump. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
open Finset LDMI Micro Arms.Dag Spool Control Lite Lite.Station
noncomputable section

variable {I X K D P Q R J : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K} {C E F G L : Finset I} {A : I → I → K}
    {p : Driver I P Q R} {s : R} {g : P → R} {e : Pulse I Q} {k : Controller w p}
    {v : Tower I Q J} {τ : Tower I P R} {μ : List X} {hs : List (Finset I)}
    {n m t W cap fuel batch lim : ℕ} {xs : List P} {recpt : Receipt I K D Q}

variable {r r' : Physical I X K} {x : Shipment I X K}

def Granted (w : Zone I X K) (C E : Finset I) (s : Physical I X K) :=
  s.1.1 ⊆ C ∧ ∃ G, G ⊆ E ∧ Provisioned w.plan w.T w.matrix s.1.1 G s.2.1 s.2.2 s.1.2

omit [DecidableEq K] [Fintype I] [Fintype X] in
theorem Granted.grow (h : Granted w C E r) (l : C ⊆ F) (u : E ⊆ G) :
    Granted w F G r := by
  obtain ⟨a,j,y,z⟩ := h
  exact ⟨a.trans l,j,y.trans u,z⟩

omit [Fintype I] [Fintype X] in
theorem granted_start (d : Scheme w.T w.H w.plan.base w.matrix) (a : StrictAnti w.plan.ord) :
    Granted w C E (prepared w μ) :=
  ⟨empty_subset _,∅,empty_subset _,.initial d a⟩

theorem Granted.read {u : Shipment I X K → Physical I X K}
    (d : Granted w C E r) (v : desk w r = .need u) (a : Station.Cleared w C x) :
    Granted w C E (u x) := by
  obtain ⟨h,j,k,m⟩ := d
  have y := raw_covered w m
  unfold report at y
  rw [m.access.local (S:=w.sources) (L:=w.live)] at y
  simp only [desk,materialize,inspectB] at v
  cases f : rawNext (w.granted r.1.1) r.2.2 r.1.2 with
  | some t => rw [f] at v;contradiction
  | none =>
    rw [f] at y v
    cases v
    cases e₁ : followB w.flag w.matrix w.sources w.live w.plan r.1.2 with
    | give => rw [e₁] at y;contradiction
    | need =>
      refine ⟨a.limit h,j,k,?_⟩
      dsimp only [acquire]
      rw [takeInput_eq (z:=x) e₁]
      exact m.need e₁

theorem Granted.give {ep : Pulse I (Mail X I K)}
    (d : Granted w C E r) (v : desk w r = .give ep r') :
    Granted w C (ep.bill.stock E) r' := by
  obtain ⟨h,j,k,m⟩ := d
  have y := raw_covered w m
  unfold report at y
  rw [m.access.local (S:=w.sources) (L:=w.live)] at y
  simp only [desk,materialize,inspectB] at v
  cases f : rawNext (w.granted r.1.1) r.2.2 r.1.2 with
  | none => rw [f] at v;contradiction
  | some t =>
    rcases t with ⟨a,b⟩
    rw [f] at y v
    cases v
    cases e₁ : followB w.flag w.matrix w.sources w.live w.plan r.1.2 with
    | need => rw [e₁] at y;contradiction
    | give y₀ t =>
      rw [e₁] at y
      obtain ⟨rfl,rfl⟩ : relayPulse (resolve w.H) ep = y₀ ∧ b = t := by simpa [relayOut,poll] using y
      rw [←expand_billed]
      refine ⟨h,expand j ep.column,?_,?_⟩
      · exact expand_limit (k.trans expand_self) (from_register E ep.column)
      have z := rawKeys_eq (w:=w.granted r.1.1) (cold:=r.2.1) (ps:=r.2.2) m.access
      dsimp only
      rw [z]
      have g₁ := m.give e₁
      exact g₁

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
