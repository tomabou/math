import FastLDMI.Blocking.Pipe.Tier.LitePlain

/-! The erasure preserves every send boundary, state, request, callback outcome and charge at arbitrary finite checkpoint fuel. -/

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


def sendLog (g : Rig I K D α) (x : OutputLog p₀ g) : OutputLog p₀ g.plain :=
  (⟨⟨g.send x.1.value.state,x.1.value.cache,x.1.value.answer,x.1.value.ledger⟩,x.1.cost⟩,x.2)

theorem plain_run (p : Port I K D) (l cap n : ℕ) (g : Rig I K D α)
    (s : g.State) (xs : List α.Wire) (C : Finset I) (y : p.Table) (m : Station.Inbox I K) :
    run p l cap n g.plain (g.send s) xs C y m =
      sendLog (p₀:=p) g (run p l cap n g s xs C y m) := by
  induction n generalizing P α C y m with
  | zero =>
    cases g <;> rfl
  | succ n ih =>
    cases g with
    | finish => rfl
    | @layer P Q α β d k g =>
      let a := runBurst l d k m cap C s.1 xs
      let t := p.serve a.value.request y m
      let b := run p l cap n g s.2 a.value.sent a.value.cache t.1.value t.2.value
      have y₁ := ih g s.2 a.value.sent a.value.cache t.1.value t.2.value
      have y₂ := ih (.layer d k g) (a.value.state,b.1.value.state)
        a.value.rest b.1.value.cache b.2.1.value b.2.2.value
      dsimp only [Rig.plain,Rig.send]
      rw [run,run]
      dsimp only
      rw [plain_burst,y₁]
      dsimp only [sendLog]
      split
      · rfl
      dsimp only [Rig.plain,Rig.send] at y₂
      rw [y₂]
      rfl

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware

