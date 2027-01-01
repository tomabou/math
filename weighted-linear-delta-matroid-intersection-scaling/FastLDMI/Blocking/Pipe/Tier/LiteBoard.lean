import FastLDMI.Blocking.Pipe.Tier.LitePlainReplay

/-! A closed physical chain has a bare input alphabet, a concrete initial state, and a report reader. Its type carries no validity predicates on data. -/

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
    {label : Receipt I K D β.Wire}
    {x y z : dev.State} {as' bs' : List α.Wire} {cs' : List β.Wire}
    {f₀ : Pulse I β.Wire}

variable {p₀ p₁ : Port I K D}


structure Board (I K D P Z : Type) [LinearOrder I] [Field K] where
  hardware : Rig I K D (Cable.bare I P)
  initial : Result hardware.State
  decode : hardware.Reports → Result Z

def Board.ofRig (g : Rig I K D α) (x : Result g.State) (f : g.Reports → Result Z) :
    Board I K D α.Wire Z :=
  ⟨g.plain,⟨g.send x.value,x.cost⟩,fun s => f (g.accept s)⟩

def Board.Read (b : Board I K D P Z) (m : Station.Inbox I K)
    (xs : List P) (win : Bool) (z : Result Z) :=
  ∃ t, b.hardware.Plays m b.initial.value xs win t ∧
    z = ⟨(b.decode t.value).value,t.cost+(b.decode t.value).cost⟩

theorem Board.read_iff (g : Rig I K D α) (x : Result g.State) (f : g.Reports → Result Z)
    (m : Station.Inbox I K) (xs : List α.Wire) (win : Bool) (z : Result Z) :
    (Board.ofRig g x f).Read m xs win z ↔
      ∃ t, g.Plays m x.value xs win t ∧ z = ⟨(f t.value).value,t.cost+(f t.value).cost⟩ := by
  constructor
  · rintro ⟨_,⟨_,s,h,rfl⟩,rfl⟩
    obtain ⟨t,d,v,c⟩ := g.play_from_plain m x.value xs h
    refine ⟨_,⟨_,t,d,rfl⟩,?_⟩
    dsimp only [ofRig]
    rw [v,c]
  rintro ⟨_,⟨_,s,h,rfl⟩,rfl⟩
  obtain ⟨t,d,v,c⟩ := g.play_to_plain m x.value xs h
  refine ⟨_,⟨_,t,d,rfl⟩,?_⟩
  dsimp only [ofRig]
  rw [v,c]

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware

