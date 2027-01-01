import FastLDMI.Blocking.Pipe.Scalar.VisitLog

/-! Decorated execution of one row fragment. Each local transition can emit a bounded word. -/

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
inductive Leg (p : Driver I P Q R) (tag : StageEvent I P Q R → List D) :
    R → List P → List Q → Bool → R → List D → Prop
  | stay {s} : Leg p tag s [] [] false s []
  | take {s f x xs ys win t z} :
      p s = .need f → Leg p tag (f x) xs ys win t z →
      Leg p tag s (x::xs) ys win t (tag (.receive s x) ++ z)
  | send {s e v xs ys win t z} :
      p s = .give e v → Leg p tag v xs ys win t z →
      Leg p tag s xs (e.message.toList ++ ys) win t (tag (.send s e) ++ z)
  | hit {s e v y t} :
      p s = .give e v → e.message = some y →
      Leg p tag s [] [y] true t (tag (.send s e))

theorem Leg.chain (h : Leg p tag₀ s xs ys false via st₁)
    (g : Leg p tag₀ via us zs win r st₂) :
    Leg p tag₀ s (xs++us) (ys++zs) win r (st₁++st₂) := by
  generalize d : false = lost at h
  induction h with
  | stay => exact g
  | take e h ih => rw [List.cons_append,List.append_assoc];exact .take e (ih g d)
  | send e h ih => rw [List.append_assoc,List.append_assoc];exact .send e (ih g d)
  | hit => contradiction

theorem Leg.complete (h : Leg p tag₀ s xs ys win r st)
    (e : win = false → ∃ f, p r = .need f) :
    ∃ bill log t, Log p s xs ys win bill log t ∧ log.flatMap tag₀ = st := by
  induction h with
  | stay =>
    obtain ⟨f,v⟩ := e rfl
    exact ⟨_,_,_,.wait v,rfl⟩
  | take a _ ih =>
    obtain ⟨_,_,_,h,u⟩ := ih e
    exact ⟨_,_,_,.receive a h,by rw [List.flatMap_cons,u]⟩
  | send a _ ih =>
    obtain ⟨_,_,_,h,u⟩ := ih e
    exact ⟨_,_,_,.send a h,by rw [List.flatMap_cons,u]⟩
  | hit a m => exact ⟨_,_,_,.hit a m,by simp⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
