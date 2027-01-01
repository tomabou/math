import FastLDMI.Blocking.Pipe.Tier.LiteReadTapeOK

/-! Parametricity in the provider. Supplying requested packed rows at their public layout cost suffices to determine the exact front clock, including speculative trials. -/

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

def Port.Same (p q : Port I K D) :=
  ∀ r y z m, (p.serve r y m).2 = (q.serve r z m).2

theorem run_same (h : Port.Same p₀ p₁) (l cap n : ℕ)
    (g : Rig I K D α) (s : g.State) (xs : List α.Wire)
    (C : Finset I) (y : p₀.Table) (z : p₁.Table) (m : Station.Inbox I K) :
    let a := run p₀ l cap n g s xs C y m
    let b := run p₁ l cap n g s xs C z m
    a.1 = b.1 ∧ a.2.2 = b.2.2 := by
  induction n generalizing P α C m y z with
  | zero => cases g <;> simp only [run,Port.wind,and_self]
  | succ n ih =>
    cases g with
    | finish => exact ⟨rfl,rfl⟩
    | @layer P Q α β d k g =>
      let a := runBurst l d k m cap C s.1 xs
      let t := p₀.serve a.value.request y m
      let u := p₁.serve a.value.request z m
      have e := h a.value.request y z m
      obtain ⟨b,c⟩ := ih g s.2 a.value.sent a.value.cache t.1.value u.1.value u.2.value
      rw [run,run]
      dsimp only
      rw [e,b,c]
      split
      · dsimp only [Port.wind,Port.thread]
        rw [e,c]
        exact ⟨rfl,rfl⟩
      let v := run p₀ l cap n g s.2 a.value.sent a.value.cache t.1.value u.2.value
      let w := run p₁ l cap n g s.2 a.value.sent a.value.cache u.1.value u.2.value
      obtain ⟨r,i⟩ := ih (.layer d k g)
        (a.value.state,w.1.value.state) a.value.rest w.1.value.cache v.2.1.value w.2.1.value w.2.2.value
      rw [r]
      dsimp only [Port.thread]
      rw [e,c,i]
      exact ⟨rfl,rfl⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware

