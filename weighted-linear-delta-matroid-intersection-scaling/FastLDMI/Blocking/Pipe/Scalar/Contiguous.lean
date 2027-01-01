import FastLDMI.Blocking.Pipe.Scalar.Chronicle

/-! Only genuine prefixes matter during replay. Two compatible terminating logs have comparable output streams. -/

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
theorem Compatible.id (win : Bool) (xs : List P) : Compatible win xs xs := by
  simp [Compatible]

theorem Compatible.extra {xs us : List P} (h : Compatible win xs us) (zs : List P) :
    Compatible win (zs ++ xs) (zs ++ us) := by
  cases win
  · exact congrArg (zs ++ ·) (show xs = us from h)
  change xs <+: us ∨ us <+: xs at h
  rcases h with ⟨s,rfl⟩|⟨s,rfl⟩
  · exact Or.inl ⟨_,List.append_assoc ..⟩
  · exact Or.inr ⟨_,List.append_assoc ..⟩

theorem Compatible.pop {x y : P} (h : Compatible win (x::xs) (y::us)) :
    x = y ∧ Compatible win xs us := by
  cases win
  · simpa [Compatible] using h
  change (x::xs) <+: (y::us) ∨ (y::us) <+: (x::xs) at h
  rcases h with ⟨s,h⟩|⟨s,h⟩
  · simp only [List.cons_append,List.cons.injEq] at h
    exact ⟨h.1,Or.inl ⟨s,h.2⟩⟩
  · simp only [List.cons_append,List.cons.injEq] at h
    exact ⟨h.1.symm,Or.inr ⟨s,h.2⟩⟩

theorem Log.compare (h : Log p s xs ys win bill events endAt)
    (g : Log p s us zs win bill₁ more final)
    (e : Compatible win xs us) : Compatible win ys zs := by
  induction h generalizing us zs bill₁ more with
  | wait a =>
    cases g with
    | wait => exact .id .. 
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
      exact ih g e'
  | send a _ ih =>
    cases g with
    | wait b | receive b _ => rw [a] at b;contradiction
    | send b g =>
      rw [a] at b
      cases b
      exact (ih g e).extra _
    | hit b t =>
      rw [a] at b
      cases b
      rw [t]
      exact Or.inr (List.prefix_append _ _)
  | hit a t =>
    cases g with
    | receive b _ => rw [a] at b;contradiction
    | send b g =>
      rw [a] at b
      cases b
      rw [t]
      exact Or.inl (List.prefix_append _ _)
    | hit b r =>
      rw [a] at b
      cases b
      rw [t] at r
      cases r
      exact .id ..

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
