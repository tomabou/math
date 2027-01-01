import FastLDMI.Audit.Epoch.Gate

/-! The outgoing tags are determined by the physical cursor, not chosen
after seeing the columns that will be requested. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
open Finset LDMI Micro Arms.Dag Spool Control Lite Lite.Station
noncomputable section

variable {I X K D P Q R J : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K} {C E F G L : Finset I} {A : I → I → K}
    {p : Driver I P Q R} {s : R} {g : P → R} {e : Pulse I Q} {k : Controller w p}
    {v : Tower I Q J} {τ : Tower I P R} {μ : List X} {hs : List (Finset I)}
    {n m t W cap fuel batch lim : ℕ} {xs : List P} {recpt : Receipt I K D Q}

variable {r r' : Physical I X K} {y : Mail X I K} {ep : Pulse I (Mail X I K)}

def posted (s : Physical I X K) (m : Mail X I K) : Tag I :=
  (s.2.2.headD none,s.2.1 m.anchor)

theorem raw_mail {G : Finset I} {cold : X → Option I} {ps : List (Option I)}
    {src dst : Cursor I X K}
    (a : F ⊆ E) (b : G ⊆ E)
    (v : Sheltered w.plan w.T w.matrix F G cold ps src)
    (o : rawNext (w.granted F) ps src = some (ep,dst)) (h : ep.message = some y) :
    Terms w E y (ps.headD none) (cold y.anchor) := by
  cases src <;> rw [rawNext] at o <;> try contradiction
  case walk q m sk e t x j =>
    simp only [dispatchWalk] at o
    split at o
    · cases o
      cases h
      exact Station.terms (w:=w) a b v rfl
    · cases o;contradiction
  all_goals (cases o; contradiction)

theorem Granted.sent (d : Granted w C E r) (l : C ⊆ E)
    (v : desk w r = .give ep r') (h : ep.message = some y) :
    (deferred w).valid E y (posted r y) := by
  obtain ⟨u,j,a,b⟩ := d
  simp only [desk,materialize,inspectB] at v
  cases f : rawNext (w.granted r.1.1) r.2.2 r.1.2 with
  | none => rw [f] at v;contradiction
  | some t =>
    rcases t with ⟨i,g⟩
    rw [f] at v
    cases v
    exact raw_mail (w:=w) (u.trans l) a b.memory f h

omit [Fintype I] [Fintype X] in
theorem request_tag {s s' : Front I X K} {p : Pulse I (Shipment I X K)}
    {z : Shipment I X K} (v : Scalar.front w s = .give p s') (t : p.message = some z) :
    z.2 = p.column := by
  unfold Scalar.front cart at v
  split at v
  · contradiction
  next e _ =>
    cases v
    dsimp only at t
    obtain ⟨j,a,rfl⟩ := Option.map_eq_some_iff.mp t
    rfl

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
