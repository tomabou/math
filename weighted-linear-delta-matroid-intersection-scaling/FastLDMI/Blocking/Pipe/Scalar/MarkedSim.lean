import FastLDMI.Blocking.Pipe.Scalar.Leg

/-! Token-preserving simulation on the replay logs. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}

variable {P₀ P₁ Q₀ Q₁ R₀ R₁ D : Type}
    {f₀ : P → P} {g₀ : Q → Q} {r₀ : R → J → Prop}
    {p : Driver I P Q R} {q : Driver I P Q J}
    {s : R} {y₀ : J} {xs us : List P} {ys zs : List Q}
    {win : Bool} {bill : Spool.Bill I}
    {a₀ a₁ : Assembly I P} {b₀ b₁ : Assembly I Q}

variable {μ : List X} {h₀ h₁ : Assembly I (Mail X I K)}
    {hs : List (Finset I)} {cap L₀ W : ℕ} {link : Memo.Link X I K}
    {v : Tower I Q J} {τ : Tower I P R}
    {F₀ F₁ : Finset I}

variable {cache cache' : Finset I} {r : R} {v₀ : Q} {d₀ : P}
    {e₀ : Pulse I Q} {code : Controller w p} {recpt : Receipt I K D Q}
    {hard : Bool} {a b c₀ cost fuel n₀ : ℕ}

variable {v₁ v₂ : J} {z₀ : R × J} {bill₁ bill₂ : Spool.Bill I}
    {parent : Script X K D W τ} {child : Script X K D W v}
    {bound : w.size ≤ W}

variable {fn : P → R} {west east : List Q}
variable {events more : List (StageEvent I P Q R)} {endAt final : Option R}
variable {st st₁ st₂ : List D} {tag₀ : StageEvent I P Q R → List D}
    {tag₁ : StageEvent I P Q J → List D} {via : R}
structure Marks (g : Q → Q) (rel : R → J → Prop)
    (a : StageEvent I P Q R → List D) (b : StageEvent I P Q J → List D) : Prop where
  recv : ∀ {s v}, rel s v → ∀ x,
    a (.receive s x) = b (.receive v x)
  emit : ∀ {s v}, rel s v → ∀ e,
    a (.send s (relayPulse g e)) = b (.send v e)

theorem Sim.log (h : Sim p q id g₀ r₀) (e : Marks g₀ r₀ tag₀ tag₁)
    (l : Log p s xs ys win bill events endAt) (r : r₀ s y₀) :
    ∃ zs es w, Log q y₀ xs zs win bill es w ∧ zs.map g₀ = ys ∧
      es.flatMap tag₁ = events.flatMap tag₀ := by
  induction l generalizing y₀ with
  | wait a =>
    obtain ⟨_,b,_⟩ := h.need r a
    exact ⟨_,_,_,.wait b,rfl,rfl⟩
  | @receive s f x xs ys w bill es u a l ih =>
    obtain ⟨_,b,y⟩ := h.need r a
    obtain ⟨_,_,_,d,k,m⟩ := ih (y x)
    exact ⟨_,_,_,.receive b d,k,by rw [List.flatMap_cons,List.flatMap_cons,e.recv r,m]⟩
  | send a l ih =>
    obtain ⟨y,v,b,rfl,j⟩ := h.give r a
    obtain ⟨_,_,_,d,k,m⟩ := ih j
    rw [sameBill]
    refine ⟨_,_,_,.send b d,?_,by rw [List.flatMap_cons,List.flatMap_cons,e.emit r,m]⟩
    simp [relayPulse,k];cases y.message <;> rfl
  | hit a m =>
    obtain ⟨z,v,b,rfl,j⟩ := h.give r a
    cases u : z.message with
    | none => simp [relayPulse,u] at m
    | some x =>
      rw [sameBill]
      exact ⟨_,_,_,.hit b u,by simpa [relayPulse,u] using m,by simp [e.emit r]⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
