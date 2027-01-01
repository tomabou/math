import FastLDMI.Blocking.Pipe.Scalar.ShipmentAnswers

/-! Decision bits for the two filters are read directly from outgoing pulse tags. Incoming letters are read from the saved receive events. -/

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
def inputOf : StageEvent I P Q R → Option P
  | .receive _ z => some z
  | .send .. => none

def present : StageEvent I P Q R → Option Bool
  | .receive .. => none
  | .send _ e => some e.message.isSome

theorem Log.input (h : Log p s xs ys win bill events endAt) :
    events.filterMap inputOf = xs := by
  induction h <;> simp [inputOf, *]

structure FilterRule (p : Driver I P Q R) (f : P → Bool) (a : R → List Bool) : Prop where
  need : ∀ {s u}, p s = .need u → a s = [] ∧ ∀ x, a (u x) = [f x]
  send : ∀ {s e t}, p s = .give e t → a s = [e.message.isSome] ∧ a t = []

theorem Log.flags {f : P → Bool} {a : R → List Bool}
    (h : Log p s xs ys win bill events endAt) (g : FilterRule p f a) :
    events.filterMap present = a s ++ xs.map f := by
  induction h with
  | wait x => simp [(g.need x).1]
  | receive x _ ih => simp [present,ih,(g.need x).1,(g.need x).2]
  | send x _ ih => simp [present,ih,(g.send x).1,(g.send x).2]
  | hit x _ => simp [present,(g.send x).1]

def Roll (a : Assembly I P) (xs : List P) (win : Bool) (log : Sheet a.stack) :=
  ∃ b, Causal a.stack a.init xs win b log

theorem mount_roll {l : Sheet b₀.stack}
    (h : Log p s xs ys win bill events endAt) (k : Roll b₀ ys win l) :
    Roll (mount p s b₀) xs win ((events,endAt),l) := by
  obtain ⟨u,v⟩ := k
  exact ⟨bill.join u,_,_,_,h,v,rfl⟩

theorem row_roll {l : Sheet b₀.stack}
    (h : Row p s xs ys win bill) (k : Roll b₀ ys win l) :
    ∃ events t, Roll (mount p s b₀) xs win ((events,t),l) := by
  obtain ⟨_,_,h⟩ := logExists h
  exact ⟨_,_,mount_roll h k⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
