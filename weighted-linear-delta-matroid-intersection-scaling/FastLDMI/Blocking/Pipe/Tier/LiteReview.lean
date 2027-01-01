import FastLDMI.Blocking.Pipe.Tier.LitePlaybackRig

/-! Full replay correctness. The only table used during the pull is the packed cache retained by the last trial. -/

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

variable {evs : List (StageEvent I P Q R)} {last : Option R}
   {z₀ : α.Wire} {sheet : Sheet τ}

theorem review (h : WiringPlan area mat L₀ W script rig)
    (l : Loaded area mat inbox C) (a : h.Ready C s X₀) (m : α.bundle C xs as')
    (t : Scalar.Causal τ s xs win bill sheet) (c : bill.columns ⊆ C) :
    ∃ w, Scalar.Causal (rig.tower inbox) X₀ as' win bill w ∧
      rig.collect inbox w = h.notes sheet ∧
      rig.fee inbox w ≤ 128 * Flow.scriptPrice script sheet + rig.balance X₀ := by
  induction h generalizing bill with
  | finish =>
    have k := (Cable.bare_iff _).mp m
    subst as'
    cases X₀
    cases s
    refine ⟨(),t,rfl,?_⟩
    simp only [Rig.fee,Flow.scriptPrice];omega
  | layer hw e r ih =>
    obtain ⟨ys,j,f,v,u,rfl⟩ := t
    obtain ⟨ds,es,y,p,q,n,i⟩ := (press_row hw l a.1 m v (bill_parts c).1).recorded
    obtain ⟨w,b,k,j⟩ := ih a.2 p u (bill_parts c).2
    refine ⟨((es,y),w),⟨_,_,_,q,b,rfl⟩,?_,?_⟩
    · simp only [Rig.collect,WiringPlan.notes,k,n]
    simp only [Rig.fee,Flow.scriptPrice,Rig.balance,Prod.eta] at i j ⊢
    omega

theorem played (h : WiringPlan area mat L₀ W script rig)
    (l : Loaded area mat inbox C) (a : h.Ready C s X₀) (m : α.bundle C xs as')
    (t : Scalar.Causal τ s xs win bill sheet) (c : bill.columns ⊆ C) :
    ∃ z, rig.Plays inbox X₀ as' win z ∧
      z.value = h.notes sheet ∧
      z.cost ≤ 128 * Flow.scriptPrice script sheet + rig.balance X₀ := by
  obtain ⟨w,y,k,i⟩ := review h l a m t c
  exact ⟨_,⟨_,_,y,rfl⟩,k,i⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware

