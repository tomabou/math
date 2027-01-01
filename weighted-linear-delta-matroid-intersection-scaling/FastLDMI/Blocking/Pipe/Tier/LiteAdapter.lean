import FastLDMI.Blocking.Pipe.Tier.LiteDeliveryLine

/-! A stateless representation change for controllers whose local state is already resident. Each successful input or output can carry one short note. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
open Flow
noncomputable section

variable {I K D P Q R J : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]
   {L₀ W₀ W cap n m t u : ℕ} {p : Driver I P Q R} {s : R} {g : P → R}
   {cache cache' : Finset I} {xs us : List P} {ys zs : List Q}
   {win hard : Bool} {bill : Spool.Bill I} {e₀ : Pulse I Q} {recpt : Receipt I K D Q}
   {r : R} {v₀ : Q} {d₀ : P}
   {a b c₀ cost fuel n₀ : ℕ} {v : Tower I Q J} {τ : Tower I P R}

variable {X T U Z : Type} {C E C₁ E₁ : Finset I}
    {code : Flow.Controller L₀ W₀ p} {mat : I → I → K} {area : Domain I}
    {inbox : Station.Inbox I K}

variable {α : Cable I P} {β : Cable I Q} {dev : Chip I K α β}
    {hw : Realizes area mat code dev} {label : Receipt I K D β.Wire}
    {x y z : dev.State} {as' bs' : List α.Wire} {cs' : List β.Wire}
    {f₀ : Pulse I β.Wire}

structure Recorder (I P Q Z : Type) where
  read : P → Option Z
  send : Pulse I Q → Option Z

def Recorder.note (k : Recorder I P Q Z) : StageEvent I P Q R → List Z
  | .receive _ x => (k.read x).toList
  | .send _ e => (k.send e).toList

def flags (I P Q : Type) : Recorder I P Q Bool :=
  ⟨fun _ => none,fun e => some e.message.isSome⟩

def silent (I P Q : Type) : Recorder I P Q Unit :=
  ⟨fun _ => none,fun _ => none⟩

def keep (I P Q : Type) : Recorder I P Q P := ⟨some,fun _ => none⟩

def adapt (c : Flow.Controller L₀ W₀ p) (read : Station.Inbox I K → α.Wire → P)
    (send : Q → β.Wire) (a : Recorder I P Q Z) : Chip I K α β where
  State := R
  Note := Z
  bank _ := 0
  poll _ s :=
    let y := c.look s
    let l := match y.value with
      | none => []
      | some (e,_) => (a.send e).toList
    ⟨(relayOut send id y.value,l),y.cost⟩
  take m s x :=
    let p := read m x
    let r := c.read s p
    ⟨(r.value,(a.read p).toList),r.cost⟩

def direct (c : Flow.Controller L₀ W₀ p) (a : Recorder I P Q Z) :
    Chip I K (Cable.bare I P) (Cable.bare I Q) :=
  adapt c (fun _ => id) id a

theorem adapter_mark (k : Recorder I P Q Z) (e : StageEvent I P Q R) :
    (k.note e).length ≤ 1 := by
  cases e <;> simp only [Recorder.note] <;> exact Option.length_toList_le ..

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware

