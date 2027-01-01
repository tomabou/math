import FastLDMI.Blocking.Pipe.Tier.LiteSlice

/-! Relating charged drivers to their semantic transitions. Shipment sanitation is the identity on all packets output by the front driver. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {q : Room d} {s : Domain I} {D P Q R J : Type}
    {p : Driver I P Q R} {st : R} {g : P → R} {r : R} {ep : Pulse I Q}

open Flow
variable {z : Device I P Q J} {f : P → P} {h : Q → Q}
    {rel : R → J → Prop} {s₀ : J} {γ : P → Prop} {η : Q → Prop} {safe : R → Prop}
    {tk : Chit I X K} {u : Shipment I X K}

def protect (H : Finset I) : Shipment I X K → Shipment I X K
  | (.fork k,t) => if k ∈ H then (.fork k,t) else (.leaf,t)
  | x => x

theorem protect_ok (h : Ticket H u) : protect H u = u := by
  rcases u with ⟨a,t⟩
  cases a with
  | fork k => exact if_pos (show k ∈ H from h)
  | _ => rfl

theorem qualified (H : Finset I) (u : Shipment I X K) : Ticket H (protect H u) := by
  rcases u with ⟨a,t⟩
  cases a with
  | fork k =>
    rw [protect]
    split
    next m => exact m
    trivial
  | _ => trivial

theorem pulse_relay (e : Pulse I Q) (z : ∀ y ∈ e.message, η y)
    (v : ∀ y, η y → h y = y) : e = relayPulse h e := by
  cases e with
  | mk m t g =>
    cases m with
    | none => rfl
    | some y =>
      have b := v y (z y rfl)
      simp [relayPulse,b]

def Step (z : Device I P Q J) (f : P → P) (rel : R → J → Prop) (u : J) :
    Act I P Q R → Prop
  | .need g => (z.poll u).value = none ∧ ∀ x, rel (g (f x)) (z.input u x).value
  | .give e s => ∃ t, (z.poll u).value = some (e,t) ∧ rel s t

theorem partner (t : Causal p γ η safe) (v : ∀ y, η y → h y = y)
    (a : ∀ s u, rel s u → safe s ∧ Step z f rel u (p s)) :
    Sim p z.driver f h rel where
  need := by
    intro s u g n e
    have b := (a s u n).2
    rw [e,Step] at b
    exact ⟨_,Device.pull b.1,b.2⟩
  give := by
    intro s u e s' n k
    obtain ⟨r,b⟩ := a s u n
    rw [k,Step] at b
    obtain ⟨_,x,y⟩ := b
    exact ⟨_,_,Device.push x,pulse_relay _ (t.send _ _ _ r k).2 v,y⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

