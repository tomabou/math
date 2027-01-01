import FastLDMI.Blocking.Pipe.Tier.LiteFrontBill

/-! Wire representations parameterized by the set of completed deliveries. A wire can carry opaque handles whose addresses are still awaiting release. -/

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

def Loaded (area : Domain I) (A : I → I → K) (m : Station.Inbox I K) (C : Finset I) :=
  ∀ i ∈ C, m i = some (Row.ofRow area (A i))

structure Cable (I P : Type) where
  Wire : Type
  rel : Finset I → P → Wire → Prop
  grow : ∀ {C E : Finset I} {x y}, C ⊆ E → rel C x y → rel E x y

namespace Cable
variable {α : Cable I P}

def bare (I P : Type) : Cable I P := ⟨P,fun _ x y => x = y,fun _ p => p⟩

def bundle (α : Cable I P) (C : Finset I) :=
  List.Forall₂ (α.rel C)

theorem more {ps : List α.Wire} (h : α.bundle C xs ps) (t : C ⊆ E) :
    α.bundle E xs ps := h.imp (fun _ _ l => α.grow t l)

theorem bare_iff (C : Finset I) :
    (bare I P).bundle C xs us ↔ xs = us := by
  change List.Forall₂ Eq xs us ↔ _
  constructor
  · intro h
    induction h with
    | nil => rfl
    | cons h _ ih => rw [h,ih]
  rintro rfl
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons rfl ih

def aligned (α : Cable I P) (C : Finset I)
    (x : Pulse I P) (y : Pulse I α.Wire) :=
  x.column = y.column ∧ x.whole = y.whole ∧ Option.Rel (α.rel C) x.message y.message

theorem linked {p : Pulse I P} {z : Pulse I α.Wire}
    (h : α.aligned C p z) : p.bill = z.bill := by
  simp only [Pulse.bill,h.1,h.2.1]

theorem bit {p : Pulse I P} {z : Pulse I α.Wire}
    (h : α.aligned C p z) : p.message.isSome = z.message.isSome := by
  rcases p with ⟨a,b,c⟩
  rcases z with ⟨x,y,w⟩
  cases h.2.2 <;> rfl

theorem transparent {p z : Pulse I P} (h : (bare I P).aligned C p z) : p = z := by
  rcases p with ⟨a,b,c⟩
  rcases z with ⟨x,y,w⟩
  change b = y ∧ c = w ∧ Option.Rel Eq a x at h
  obtain ⟨rfl,rfl,k⟩ := h
  cases k with
  | none => rfl
  | some h => rw [h]

end Cable

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware

