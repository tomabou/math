import FastLDMI.Audit.Epoch.Relays

/-! The handover step touches the left operand, which is already
resident. The right operand stays delayed until the next checkpoint. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
open Finset LDMI Micro Arms.Dag Spool Control Lite Lite.Station
noncomputable section

variable {I X K D P Q R J : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K} {C E F G L : Finset I} {A : I → I → K}
    {p : Driver I P Q R} {s : R} {g : P → R} {e : Pulse I Q} {k : Controller w p}
    {v : Tower I Q J} {τ : Tower I P R} {μ : List X} {hs : List (Finset I)}
    {n m t W cap fuel batch lim : ℕ} {xs : List P} {recpt : Receipt I K D Q}

def owing (w : Zone I X K) (C : Finset I) (s : Option (Mail X I K)) (z : Tag I) :=
  ∀ y, s = some y → Due w.matrix C (postB w.plan w.T y) z.2 y.y

def hand (u : w.stock = ∅) :
    Rule (.regular (releaseCode w) (by decide)) (leftReady w) (received w.matrix X) where
  queue C _ s z := owing w C s z
  send _ z _ := (none,z.2)
  grow l _ r y f := (r y f).more l
  gate _ := empty_gate u _ _
  take := by
    rintro _ _ (_|s) _ _ x _ _ _ k v
    · cases k
      intro y e
      cases e
      exact v.2
    contradiction
  give := by
    rintro C E (_|s) z e r l g k
    · contradiction
    cases k
    refine ⟨fun y p => by contradiction,?_⟩
    intro y v
    cases v
    rw [←expand_billed]
    exact ⟨rfl,Hardware.pay_due (g _ rfl) l⟩

def unload (u : w.stock = ∅) :
    Rule (.regular (unpackCode w) (by decide)) (received w.matrix X) (plain I _) :=
  independent _ _ _ _ u resident_received (by intros;rfl)

def terminal (u : w.stock = ∅) :
    Rule (.regular (endCode w) (by decide)) (received w.matrix X) (plain I _) :=
  independent _ _ _ _ u resident_received (by intros;rfl)

def paired (u : w.stock = ∅) (D : Type) :
    Rule (.regular (terminalCode w D) (by decide)) (plain I _) (plain I _) :=
  independent _ _ (terminalCode w D) (by decide) u (resident_plain (A:=w.matrix)) (by intros;rfl)

def bids (u : w.stock = ∅) (D : Type) :
    Rule (.regular (openCode w D) (by decide)) (plain I _) (received w.matrix X) :=
  independent _ _ (openCode w D) (by decide) u (resident_plain (A:=w.matrix)) (fun _ _ => ⟨rfl,fun _ e => by contradiction⟩)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
