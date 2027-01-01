import FastLDMI.Blocking.Pipe.Tier.LiteReleaseLine
import FastLDMI.Blocking.Pipe.Series.PeriodSpec
import FastLDMI.Blocking.Pipe.Tier.LiteDeferred

/-!
# Paid columns in the epoch controller

A tag is a proof annotation on a pointer. It is never tested by the scheduler.
A fresh numeral in the tag identifies the source column of a delayed pointer.
The first set in a status denotes columns already in the table on entry to a
producer. Its second set also counts requests emitted by that producer.
-/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
open Finset LDMI Micro Arms.Dag Spool Control Lite Lite.Station
noncomputable section

variable {I X K D P Q R J : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K} {C E F G L : Finset I} {A : I → I → K}
    {p : Driver I P Q R} {s : R} {g : P → R} {e : Pulse I Q} {k : Controller w p}
    {v : Tower I Q J} {τ : Tower I P R} {μ : List X} {hs : List (Finset I)}
    {n m t W cap fuel batch lim : ℕ} {xs : List P} {recpt : Receipt I K D Q}

abbrev Tag (I : Type) := Option I × Option I
def localTag (I : Type) : Tag I := (none,none)

structure Signal (I P : Type) where
  valid : Finset I → P → Tag I → Prop
  grow : ∀ {C E x h}, C ⊆ E → valid C x h → valid E x h

def plain (I P : Type) : Signal I P where
  valid _ _ a := a = localTag I
  grow _ p := p

def cleared (w : Zone I X K) : Signal I (Shipment I X K) where
  valid C x h := h = localTag I ∧ Station.Cleared w C x
  grow e p := ⟨p.1,p.2.raw.more e,p.2.one.more e,p.2.two.more e⟩

def invoiceOne (I X K : Type) [LinearOrder I] [Fintype I] : Signal I (Shipment I X K) where
  valid C x h := h = localTag I ∧ Pledged C x.2
  grow e p := ⟨p.1,p.2.more e⟩

def invoiceTwo (w : Zone I X K) : Signal I (Shipment I X K) where
  valid C x h := h = localTag I ∧ Pledged C x.2 ∧ Pledged C (preA w.plan w.T x)
  grow e p := ⟨p.1,p.2.1.more e,p.2.2.more e⟩

def deferred (w : Zone I X K) : Signal I (Mail X I K) where
  valid C x h := Terms w C x h.1 h.2
  grow e p := ⟨p.1.more e,p.2.more e⟩

def Open (A : I → I → K) (C : Finset I) (t : Option I) (x : I → K) :=
  ∀ i, t = some i → i ∈ C ∧ x = A i

omit [LinearOrder I] [Field K] [DecidableEq K] [Fintype I] in
theorem Open.more {t : Option I} {x : I → K} (v : Open A C t x) (l : C ⊆ E) :
    Open A E t x := fun i e => ⟨l (v i e).1,(v i e).2⟩

def leftReady (w : Zone I X K) : Signal I (Mail X I K) where
  valid C x h := Open w.matrix C h.1 x.x ∧ Due w.matrix C (postB w.plan w.T x) h.2 x.y
  grow e p := ⟨p.1.more e,p.2.more e⟩

def Signal.ready (a : Signal I P) (C : Finset I) (xs : List P) (ys : List (Tag I)) :=
  List.Forall₂ (a.valid C) xs ys

omit [LinearOrder I] [Fintype I] in
theorem Signal.promote {a : Signal I P} {ys : List (Tag I)} (h : a.ready C xs ys) (l : C ⊆ E) :
    a.ready E xs ys := h.imp fun _ _ e => a.grow l e

omit [LinearOrder I] [Fintype I] in
theorem plain_batch (C : Finset I) (xs : List P) :
    (plain I P).ready C xs (xs.map (fun _ => localTag I)) := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons rfl ih

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
