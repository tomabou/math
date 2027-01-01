import FastLDMI.Blocking.Pipe.Tier.LiteAdapter

/-! Exact one-step accounting for a controller with transparent state, including the bid and first/last row ports. -/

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

def adapt_ok (area : Domain I) (A : I → I → K)
    (c : Flow.Controller L₀ W₀ p) (read : Station.Inbox I K → α.Wire → P)
    (send : Q → β.Wire) (a : Recorder I P Q Z)
    (input : ∀ {C M x y}, Loaded area A M C → α.rel C x y → read M y = x)
    (output : ∀ C q, β.rel C q (send q)) :
    Realizes area A c (adapt c read send a) where
  mark := a.note
  valid _ _ := Eq
  grow _ _ k := k
  wait := by
    intro C E M s y g u v k t
    change s = y at k
    subst y
    simp only [adapt,c.look_eq,report,t,poll,relayOut,Option.map_none]
  need := by
    intro C E M s y g x z u v k t r
    change s = y at k
    subst y
    simp only [adapt,input v r,c.read_eq t]
    exact ⟨trivial,rfl,trivial,Credit.neutral ..⟩
  give := by
    intro C E M s y e t u v k r
    change s = y at k
    subst y
    refine ⟨relayPulse send e,t,?_,⟨rfl,rfl,?_⟩,rfl,Credit.neutral ..⟩
    · simp only [adapt,c.look_eq,report,r,poll,relayOut,Option.map_some,id_eq,Recorder.note]
    change Option.Rel _ _ (e.message.map send)
    cases e.message with
    | none => exact .none
    | some z => exact .some (output _ z)
  one := adapter_mark a

def direct_ok (area : Domain I) (A : I → I → K)
    (c : Flow.Controller L₀ W₀ p) (a : Recorder I P Q Z) :
    Realizes area A c (direct c a) :=
  adapt_ok (α:=Cable.bare I P) (β:=Cable.bare I Q) area A c (fun _ => id) id a (fun _ p => Eq.symm p) (fun _ _ => rfl)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware

