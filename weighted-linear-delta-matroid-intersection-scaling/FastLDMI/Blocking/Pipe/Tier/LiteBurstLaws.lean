import FastLDMI.Blocking.Pipe.Tier.LiteBurstRun

/-! The warm and pending sets can differ throughout a burst. Endpoint agreement is required only after its entire request has been installed. -/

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

theorem bundle_push {o : Option Q} {q : Option β.Wire}
    (h : Option.Rel (β.rel C) o q) (v : C ⊆ E) (a : β.bundle E ys cs') :
    β.bundle E (optPush o ys) (optPush q cs') := by
  cases h with
  | none => exact a
  | some h => exact .cons (β.grow v h) a

theorem check_time (h : β.aligned E e₀ f₀) :
    checkTime C e₀ = checkTime C f₀ ∧ messageTime e₀.message = messageTime f₀.message := by
  simp only [checkTime,messageTime,h.1,h.2.1,Cable.bit h,and_self]

theorem burst_take_time {t x y a b u v : ℕ}
    (p : t + v ≤ 128*u + y) (q : Credit.Covers x y b) :
    askTime+dispatchTime+a+takeTime+dispatchTime+Credit.settled x y b+t+v ≤
      128*(askTime+a+takeTime+b+u)+x := by
  have s := Credit.settles q
  have z : dispatchTime+dispatchTime ≤ 127*(askTime+takeTime) := by decide
  omega

theorem burst_give_time {t x y b u v d₁ d₂ d₃ : ℕ}
    (p : t + v ≤ 128*u + y) (q : Credit.Covers x y b) :
    askTime+dispatchTime+Credit.settled x y b+giveTime+d₁+d₂+d₃+t+v ≤
      128*(askTime+b+giveTime+d₁+d₂+d₃+u)+x := by
  have s := Credit.settles q
  have z : dispatchTime ≤ 127*askTime := by decide
  omega

theorem burst_idle_time {a v : ℕ} :
    askTime+dispatchTime+a+waitingTime+v ≤ 128*(askTime+a+waitingTime)+v := by
  have z : dispatchTime ≤ 127*askTime := by decide
  omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware

