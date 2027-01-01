import FastLDMI.Blocking.Pipe.Scalar.Contiguous

/-! The causal cutoff is forced by the last emitted message. -/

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
theorem Log.rigid (h : Log p s xs ys win bill events endAt)
    (g : Log p s us zs win bill₁ more final)
    (e : Compatible win xs us) (f : ys = zs) :
    xs = us ∧ bill = bill₁ ∧ events = more ∧ endAt = final := by
  induction h generalizing us zs bill₁ more with
  | wait a =>
    cases g with
    | wait => exact ⟨rfl,rfl,rfl,rfl⟩
    | receive => simp [Compatible] at e
    | send b _ => rw [a] at b;contradiction
  | receive a _ ih =>
    cases g with
    | wait => simp [Compatible] at e
    | send b _ | hit b _ => rw [a] at b;contradiction
    | receive b g =>
      rw [a] at b
      cases b
      obtain ⟨rfl,e'⟩ := e.pop
      obtain ⟨rfl,rfl,rfl,rfl⟩ := ih g e' f
      exact ⟨rfl,rfl,rfl,rfl⟩
  | send a step ih =>
    cases g with
    | wait b | receive b _ => rw [a] at b;contradiction
    | send b g =>
      rw [a] at b
      cases b
      obtain ⟨rfl,rfl,rfl,rfl⟩ := ih g e (List.append_cancel_left f)
      exact ⟨rfl,rfl,rfl,rfl⟩
    | hit b t =>
      rw [a] at b
      cases b
      simp [t,step.row.out] at f
  | hit a t =>
    cases g with
    | receive b _ => rw [a] at b;contradiction
    | send b g =>
      rw [a] at b
      cases b
      exact False.elim (g.row.out (by simpa [t] using f.symm))
    | hit b r =>
      rw [a] at b
      cases b
      exact ⟨rfl,rfl,rfl,rfl⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
