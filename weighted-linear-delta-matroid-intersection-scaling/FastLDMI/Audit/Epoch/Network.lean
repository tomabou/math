import FastLDMI.Audit.Epoch.Handover

/-! A wiring diagram is fixed once for the full script, before any
request is run. The tag stack is erased from the costed execution. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
open Finset LDMI Micro Arms.Dag Spool Control Lite Lite.Station
noncomputable section

variable {I X K D P Q R J : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K} {C E F G L : Finset I} {A : I → I → K}
    {p : Driver I P Q R} {s : R} {g : P → R} {e : Pulse I Q} {k : Controller w p}
    {v : Tower I Q J} {τ : Tower I P R} {μ : List X} {hs : List (Finset I)}
    {n m t W cap fuel batch lim : ℕ} {xs : List P} {recpt : Receipt I K D Q}

inductive Network (A : I → I → K) : {P R : Type} → {τ : Tower I P R} →
    Script X K D W τ → Signal I P → Type 1
  | endpt : Network A .finish (plain I Unit)
  | layer {P Q R J} {p : Driver I P Q R} {v : Tower I Q J}
      {w : Zone I X K} {k : Controller w p} {a : Signal I P} {b : Signal I Q}
      {c : Script X K D W v} {bound : w.size ≤ W} {l : Receipt I K D Q} :
      w.matrix = A → Rule k a b → Network A c b →
      Network A (.layer bound l k c) a

def Tags : {P R : Type} → Tower I P R → Type
  | _,_,.endpt => Unit
  | _,_,.layer _ t => Tag I × Tags t

def blank : {P R : Type} → (t : Tower I P R) → Tags t
  | _,_,.endpt => ()
  | _,_,.layer _ t => (localTag I,blank t)

def Prepared (C : Finset I) : {P R : Type} → {τ : Tower I P R} →
    {c : Script X K D W τ} → {a : Signal I P} →
    Network A c a → R → Tags τ → Prop
  | _,_,_,_,_,.endpt,_,_ => True
  | _,_,_,_,_,.layer _ f n,s,z =>
    f.queue C C s.1 z.1 ∧ Prepared C n s.2 z.2

theorem Prepared.more {c : Script X K D W τ} {a : Signal I P}
    {N : Network A c a} {z : Tags τ} (v : Prepared C N s z) (u : C ⊆ E) :
    Prepared E N s z := by
  induction N with
  | endpt => trivial
  | layer _ f _ ih => exact ⟨f.grow u u v.1,ih v.2⟩

def networkSegment (w : Zone I X K) (h : w.size ≤ W) (μ : List X)
    (lower : Assembly I (Mail X I K)) {d : Script X K D W lower.stack}
    (u : w.stock = ∅) (net : Network w.matrix d (received w.matrix X)) :
    Network w.matrix (scriptSegment w h μ lower d) (received w.matrix X) :=
  .layer rfl (unload u)
    (.layer rfl (submitted u)
      (.layer rfl (first u)
        (.layer rfl (second u)
          (.layer rfl (creditRule w)
            (.layer rfl (outgoing u)
              (.layer rfl (hand u) net))))))

def networkLine (w : Zone I X K) (u : w.stock = ∅) (μ : List X) (L : Finset I) :
    (hs : List (Finset I)) →
    Network w.matrix (scriptLine (D:=D) w μ L hs) (received w.matrix X)
  | [] => .layer rfl (terminal u) .endpt
  | H::hs => networkSegment ((w.atLive L).slab H) le_rfl μ (line w μ (L \ H) hs)
      u (networkLine w u μ (L \ H) hs)

def wired (w : Zone I X K) (u : w.stock = ∅) (μ : List X) (hs : List (Finset I)) (D : Type) :
    Network w.matrix (stackCode w μ hs D) (plain I _) :=
  .layer rfl (paired u D) (.layer rfl (bids u D) (networkLine w u μ w.live hs))

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
