import FastLDMI.Blocking.Pipe.Tier.LiteResume

/-! Soundness, measured cost and interleaving for arbitrary finite checkpoint schedules. This includes unsuccessful searches and premature guard exhaustion. -/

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

variable {script : Flow.Script I K D L₀ W τ} {rig : Rig I K D α}
    {line : WiringPlan area mat L₀ W script rig}
    {child : Flow.Script I K D L₀ W v} {under : Rig I K D β}
    {evidence : WiringPlan area mat L₀ W child under}


variable {port : Port I K D} {T₀ : port.Table} {X₀ : rig.State} {Y₀ : under.State}

variable {h₀ : W₀ ≤ W} {ticket : Ticketing β recpt label}
    {first : Result (Delivery I D P Q R)}
    {act : Result (Delivery I D α.Wire β.Wire dev.State)}
    {next₀ : Result (ArrivalLog I D J)} {mid : OutputLog port under}
    {final : Result (ArrivalLog I D (R × J))}
    {end₀ : OutputLog port (.layer dev label under)}
    {i₀ : rig.State} {q₀ : Station.Inbox I K}

theorem run_ok (hw : WiringPlan area mat L₀ W script rig)
    (p : port.Supplies area mat) (cap n : ℕ) (u : Loaded area mat inbox C)
    (a : hw.Ready C s X₀) (b : α.bundle C xs as') (y : port.Table) :
    Simulated hw port X₀ C y inbox (Flow.tour L₀ cap n script s xs C)
      (run port L₀ cap n rig X₀ as' C y inbox) := by
  induction n generalizing P R C inbox y with
  | zero =>
    cases hw with
    | finish =>
      have j := (Cable.bare_iff _).mp b
      subst as'
      rw [Flow.tour,run]
      exact ⟨Subset.rfl,a,rfl,rfl,rfl,u,rfl,by dsimp only [atEnd];omega⟩
    | layer =>
      rw [Flow.tour,run]
      exact ⟨Subset.rfl,a,rfl,rfl,rfl,u,rfl,by dsimp only [atLimit];omega⟩
  | succ n ih =>
    cases hw with
    | finish =>
      have j := (Cable.bare_iff _).mp b
      subst as'
      rw [Flow.tour,run]
      exact ⟨Subset.rfl,a,rfl,rfl,rfl,u,rfl,by dsimp only [atEnd];omega⟩
    | @layer _ _ _ _ _ _ _ _ _ budget rc token code dev k z v t h =>
      have r := runBurst_ok v t u Subset.rfl a.1 b cap
      let m := runBurst L₀ dev token inbox cap C X₀.1 as'
      let x := port.serve m.value.request y inbox
      have f := loaded_burst (T₀:=y) p u r (Flow.pump_stored ..)
      have d := ih h f (WiringPlan.move a.2 r.grows) r.sent x.1.value
      rw [Flow.tour,run]
      dsimp only
      rw [r.cache.symm,d.answer.symm,r.hard.symm]
      split
      · exact done r d
      obtain ⟨j,l⟩ := joined (h₀:=budget) (ticket:=t) r d
      rw [←d.cache]
      exact resumed r d (ih _ d.packed j l _)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware

