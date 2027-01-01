import FastLDMI.Audit.Epoch.Rule

/-! The front asks for its raw branch key. The next two relays ask
for the two possible preimages before the credit desk can accept input. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
open Finset LDMI Micro Arms.Dag Spool Control Lite Lite.Station
noncomputable section

variable {I X K D P Q R J : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K} {C E F G L : Finset I} {A : I → I → K}
    {p : Driver I P Q R} {s : R} {g : P → R} {e : Pulse I Q} {k : Controller w p}
    {v : Tower I Q J} {τ : Tower I P R} {μ : List X} {hs : List (Finset I)}
    {n m t W cap fuel batch lim : ℕ} {xs : List P} {recpt : Receipt I K D Q}

def submitted (u : w.stock = ∅) :
    Rule (.regular (requestCode w) (by decide)) (plain I _) (invoiceOne I X K) where
  queue _ _ _ _ := True
  send _ _ _ := localTag I
  grow _ _ _ := trivial
  gate _ := empty_gate u _ _
  take _ _ _ _ := trivial
  give := by
    intro C E s z e r l _ k
    refine ⟨trivial,fun y v => ⟨rfl,?_⟩⟩
    rw [request_tag k v,←expand_billed]
    exact from_register _ _

def holding (a : Signal I P) (C : Finset I) (s : Option P) (z : Tag I) :=
  ∀ y, s = some y → a.valid C y z

def precharged (u : w.stock = ∅) (a b : Signal I P) {f : P → Option I}
    (op : Program w n f) (t : n+65 ≤ 59000)
    (h : ∀ {C y z}, a.valid C y z → b.valid (expand C (f y)) y z) :
    Rule (.regular (relay w op) t) a b where
  queue C _ s z := holding a C s z
  send _ z _ := z
  grow l _ r y f := a.grow l (r y f)
  gate _ := empty_gate u _ _
  take := by
    rintro _ _ (_|s) _ _ x _ _ _ k v
    · cases k
      intro y e
      cases e
      exact v
    contradiction
  give := by
    rintro C E (_|s) z e r l g k
    · contradiction
    cases k
    refine ⟨fun y p => by contradiction,?_⟩
    intro y v
    cases v
    rw [←expand_billed]
    exact h (a.grow l (g _ rfl))

def first (u : w.stock = ∅) :
    Rule (.regular (relay w (firstFee w)) (by decide)) (invoiceOne I X K) (invoiceTwo w) :=
  precharged u _ _ (firstFee w) (by decide)
    (fun h => ⟨h.1,h.2.more expand_self,from_register _ _⟩)

def second (u : w.stock = ∅) :
    Rule (.regular (relay w (secondFee w)) (by decide)) (invoiceTwo w) (cleared w) :=
  precharged u _ _ (secondFee w) (by decide)
    (fun h => ⟨h.1,h.2.1.more expand_self,h.2.2.more expand_self,from_register _ _⟩)

def outgoing (u : w.stock = ∅) :
    Rule (.regular (relay w (leftFee w)) (by decide)) (deferred w) (leftReady w) :=
  precharged u _ _ (leftFee w) (by decide)
    (fun h => ⟨Hardware.pay_due h.1 Subset.rfl,h.2.more expand_self⟩)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
