import FastLDMI.Blocking.Pipe.Tier.LitePlainRun

/-! Erasing the cable predicates preserves both the forward and the reverse implication for every finite physical playback. -/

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


theorem Chip.plain_note (u : Chip I K α β) (m : Station.Inbox I K) :
    u.plain.note m = u.note m := by
  funext e
  cases e <;> rfl

theorem Chip.plain_pollFee (u : Chip I K α β) (m : Station.Inbox I K) :
    u.plain.pollFee m = u.pollFee m := by
  funext s
  simp only [Chip.pollFee,Chip.plain]
  split <;> rename_i h <;> rw [h]

theorem Chip.plain_lineFee (u : Chip I K α β) (m : Station.Inbox I K) :
    u.plain.lineFee m = u.lineFee m := by
  have e : u.plain.eventFee m = u.eventFee m := by
    funext t
    cases t <;> simp only [Chip.eventFee,plain_pollFee] <;> rfl
  have f : u.plain.lastFee m = u.lastFee m := by
    funext t
    cases t <;> simp only [Chip.lastFee,plain_pollFee]
  funext t
  simp only [Chip.lineFee,e,f]

namespace Rig

theorem play_to_plain (g : Rig I K D α) (m : Station.Inbox I K)
    (x : g.State) (xs : List α.Wire) {s : Sheet (g.tower m)}
    (h : Scalar.Causal (g.tower m) x xs win bill s) :
    ∃ t, Scalar.Causal (g.plain.tower m) (g.send x) xs win bill t ∧
      g.accept (g.plain.collect m t) = g.collect m s ∧ g.plain.fee m t = g.fee m s := by
  induction g generalizing bill with
  | finish =>
    cases x
    exact ⟨(),h,rfl,rfl⟩
  | layer u k g ih =>
    obtain ⟨ys,v,w,a,b,rfl⟩ := h
    obtain ⟨t,l,r,i⟩ := ih _ _ b
    refine ⟨(s.1,t),⟨_,_,_,a,l,rfl⟩,?_,?_⟩
    · dsimp only [plain,collect,accept]
      rw [r,Chip.plain_note]
    dsimp only [plain,fee]
    rw [i,Chip.plain_lineFee]

theorem play_from_plain (g : Rig I K D α) (m : Station.Inbox I K)
    (x : g.State) (xs : List α.Wire) {t : Sheet (g.plain.tower m)}
    (h : Scalar.Causal (g.plain.tower m) (g.send x) xs win bill t) :
    ∃ s, Scalar.Causal (g.tower m) x xs win bill s ∧
      g.accept (g.plain.collect m t) = g.collect m s ∧ g.plain.fee m t = g.fee m s := by
  induction g generalizing bill with
  | finish =>
    cases x
    exact ⟨(),h,rfl,rfl⟩
  | layer u k g ih =>
    obtain ⟨ys,v,w,a,b,rfl⟩ := h
    obtain ⟨s,l,r,i⟩ := ih _ _ b
    refine ⟨(t.1,s),⟨_,_,_,a,l,rfl⟩,?_,?_⟩
    · dsimp only [plain,collect,accept]
      rw [r,Chip.plain_note]
    dsimp only [plain,fee]
    rw [i,Chip.plain_lineFee]

end Rig

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware

