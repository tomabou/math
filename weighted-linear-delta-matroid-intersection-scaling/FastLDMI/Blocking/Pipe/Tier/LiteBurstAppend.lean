import FastLDMI.Blocking.Pipe.Tier.LiteBurstLaws

/-! Post a pulse to the existing request, preserving both the reported bid and the ordered queue. -/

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

theorem append_give {d : Result (Delivery I D P Q R)}
    {t : Result (Delivery I D α.Wire β.Wire dev.State)} (a : ℕ)
    (b : β.aligned (e₀.bill.stock E) e₀ f₀)
    (q : Credit.Covers (dev.bank x) (dev.bank y) a)
    (c : Ticketing β recpt label)
    (h : BurstFit hw C (e₀.bill.stock E) y d t) :
    BurstFit hw C E x
      ⟨d.value.post recpt E e₀,askTime+a+giveTime+checkTime E e₀+recpt.time e₀+
        messageTime e₀.message+d.cost⟩
      ⟨t.value.post label E f₀,askTime+dispatchTime+
        Credit.settled (dev.bank x) (dev.bank y) a+giveTime+checkTime E f₀+
        label.time f₀+messageTime f₀.message+t.cost⟩ := by
  refine ⟨Finset.subset_union_left.trans h.grows,h.state,h.cache,h.hard,?_,h.rest,
    bundle_push b.2.2 h.grows h.sent,?_⟩
  · simp only [Delivery.post,Request.insert,h.request,b.1,(c.same b).1]
  dsimp only [Delivery.post]
  rw [(check_time (C:=E) b).1,(check_time (C:=E) b).2,(c.same b).2]
  exact burst_give_time h.price q

theorem runBurst_give (M : Station.Inbox I K) (l : List dev.Note)
    (h : dev.poll M x = ⟨(some (f₀,y),l),a⟩) :
    runBurst L₀ dev label M (n+1) E x as' =
      let t := runBurst L₀ dev label M (n+1-f₀.bill.gas L₀ E)
        (f₀.bill.stock E) y as'
      ⟨t.value.post label E f₀,askTime+dispatchTime+
        Credit.settled (dev.bank x) (dev.bank y) a+giveTime+checkTime E f₀+
        label.time f₀+messageTime f₀.message+t.cost⟩ := by
  rw [runBurst.eq_def]
  simp only [h,checkout_eq,register_eq]

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware

