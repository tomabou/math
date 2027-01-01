import FastLDMI.Blocking.Pipe.Tier.LiteBurstAppend

/-! Stepwise soundness of concrete bursts under arbitrary speculative input and fuel, without changing or augmenting the inbox. -/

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

theorem runBurst_ok (hw : Realizes area mat code dev) (c : Ticketing β recpt label)
    (v : Loaded area mat inbox C) (t : C ⊆ E) (a : hw.valid C E s x)
    (b : α.bundle C xs as') (n : ℕ) :
    BurstFit hw C E x (Flow.pump L₀ code recpt n E s xs)
      (runBurst L₀ dev label inbox n E x as') := by
  induction n using Nat.strong_induction_on generalizing E s x xs as' with
  | h n ih =>
    cases n with
    | zero =>
      rw [Flow.pump,runBurst]
      exact ⟨Subset.rfl,a,rfl,rfl,rfl,b,.nil,by dsimp only [Delivery.stop];omega⟩
    | succ n =>
      cases j : p s with
      | need g =>
        have w := hw.wait t v a j
        cases b with
        | nil =>
          rw [Flow.pump_empty j,runBurst.eq_def]
          simp only [w]
          exact ⟨Subset.rfl,a,rfl,rfl,rfl,.nil,.nil,burst_idle_time⟩
        | @cons d m ds ms z zz =>
          obtain ⟨d',_,u,k⟩ := hw.need t v a j z
          have r := ih n (by omega) t d' zz
          rw [Flow.pump_take j,runBurst.eq_def]
          simp only [w]
          refine ⟨r.grows,r.state,r.cache,r.hard,r.request,r.rest,r.sent,?_⟩
          rw [←u]
          exact burst_take_time r.price k
      | give e r =>
        obtain ⟨f,y,k,l,u,w⟩ := hw.give t v a j
        have m := (e.price L₀ E).1
        have q : n+1-e.bill.gas L₀ E < n+1 := by omega
        have d := ih _ q (t.trans Finset.subset_union_left) u b
        rw [Flow.pump_give j,runBurst_give inbox _ k]
        simp only [←Cable.linked l]
        exact append_give _ l w c d

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware

