import NR53.RenumberEngine
import NR53.RelayOrder

/-! The price clock and its remaining horizon advance together when an earliest contact is removed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm.Renumber
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j r s t w c l d : ℕ}
variable {h : ℕ} {b b' : Bool}
variable {u : Plan} {z : Banks} {P : Clocks} {K : Keys} {x y : Addr}
variable {D D' : ℤ} {r₀ : Addr → Bool}
variable {f : Result} {a₀ : Record} {L : Keys}
open NR53.Front
variable {a : Drive F}
variable {Q V : Axis} {σ : Mem ℕ} {B : Grid F} {A : I → Drive F}
  {Y : I → X} {J : Jump} {v : Held.Frame F} {g : Routing} {S : I → Mem ℕ}

open Relay

variable {e : Relay.Book} {f : Relay.Data}

def tickAt (σ : Mem ℕ) (a : Drive F) (f : Relay.Data) (r : Jump) (K : Keys) : Relay.Data :=
  ⟨axisAt σ (flow (frontPrice a) (frontSpeed a) r.1),axisAt σ (frontSpeed a),
    laterBoth f.clocks r.1,K,f.left-r.1⟩

theorem Step.agree (r : Step e.1 σ a f.clocks f.keys e.2.1 J k) (s : Agree e f)
    (t : Primed e.1 σ a f.clocks f.keys e.2.2 e.2.1)
    (l : deadline a ≤ f.left) (v : Same e.1 f.price (axisAt σ (frontPrice a))) :
    ∃ L, Agree (stepNow e J).1 (tickAt σ a f J L) ∧
      load e.1 (tickAt σ a f J L) + k = load e.1 f := by
  have b : J.1 ≤ f.left :=
    r.correct.trans_le (((ticks_rectangle t.dims).mp le_rfl).1.trans l)
  have p : J.1 + (f.left-J.1) ≤ f.left := by omega
  obtain ⟨L,z,c,g⟩ := r.next
  have h := (same_ceiling s.top v).advance p t.clocks.rates
  rw [axis_flow] at h
  exact ⟨L,⟨s.size,s.small,s.fit,s.margin.advance p,h,z,g⟩,c⟩

end NR53.Alarm.Renumber
