import FastLDMI.Blocking.Pipe.Traverse

/-! DP2 for an arbitrary number of row slabs. Per-slab work is linear in total distinct names and depth, while all marked extra cuts together cost at most four times the number of active roots. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}
variable {T H R E V M N : Finset I} {f g p r c d : I → K}

variable {φ ψ : I → I}

variable {J : Finset I} {o : Arms.Dag.Order I}

variable {X : Type} {a₁ a₂ a₃ a₄ : X}
namespace Memo

variable {b₀ b₁ b₂ : Memo X I K}

variable {ord : I → X} {plan : Plan I K} {ans : Option (Plan I K)}

variable [LinearOrder X] {d : Arms.Dag.Order X} {e : X} {Z : Finset X}
    {tag : Option X}

variable {Y : Type} {okay : Y → Prop} {step : Deck.Child X Y I K}
    {y₀ y₁ : Y} {μ ν : List X} {c₀ c₁ c₂ : ℕ}

variable {c : Machine I X} {s₀ s₁ s₂ s₃ : Tape X I K Y}
    {q₀ q₁ : Reply I K} {tr : Lane.Tree I}

variable {p₀ p₁ p₂ : Notice X I K Y}

variable [DecidableEq K] {j₀ j₁ j₂ : Job I X K} {t₀ t₁ t₂ : Lane.Tree I}
variable {q : Argument I X K}

variable {F G E B₀ : Finset X} {m : Y → ℕ} {n₀ n₁ : ℕ}

variable {courier : Courier step} {base : I → I} {δ : Deck I X}

variable {j : Packet I X K} {z₀ z₁ z₂ : X → X}

variable {b : Receiver X I K Y} {a a' : Arrival X I K Y}

variable {qs rs : List (Packet I X K)} {b₁ b₂ : Receiver X I K Y}
    {a₀ a₁ a₂ : Arrival X I K Y}

variable {ys zs : List (Arrival X I K Y)}

variable {ms ns : List (Mail X I K)} {idx : Y → ℕ} {win : Bool} {y₂ : Y}
    {letter : Mail X I K}

variable {sink : Sink X Y I K} {s t t' : Journal X Y I K}

variable {p : Ports X} {budget : ℕ} {a₁ a₂ : X}

variable {service : Sink X (Receiver X I K Y) I K}
    {a₀ a₁ a₂ : Arrival X I K Y}
    {src dst : Journal X (Receiver X I K Y) I K}

variable {d u : Link X I K} {cap width depth : ℕ}
    {endq : d.Queue} {hs : List (Finset I)}

variable {result : Journal X (Receiver X I K d.Queue) I K} {r₀ : Arrival X I K d.Queue}
    {rs₀ : List (Arrival X I K d.Queue)}

theorem Cascade.traverse (g : Cascade A S c μ p cap L hs d)
    (e : Feed A S L U c μ cap width d endq R win)
    (h : 2 * U.card + width + hs.length ≤ cap) :
    ∃ loads, Traversed A S c μ p cap L U width hs d endq R win loads ∧
      Counted cap U hs loads := by
  induction g generalizing U width R win with
  | bottom h₀ =>
    obtain ⟨ms,t⟩ := e.history.transcript Journal.serial
    have y : endq.log = ms := t.log
    subst ms
    exact ⟨_,.bottom t,by simp [Counted]⟩
  | @push L H hs d v w g ih =>
    rw [List.length_cons] at h
    have l : 2 * U.card + width ≤ cap := by omega
    have u := e.congr (c':=c.slab H) rfl rfl
    obtain ⟨ys,a,m⟩ := u.ship v w g.sound l
    have r := m.control v g.sound u l
    have t := (m.down v g.sound u.active u.paid l).congr (c':=c) rfl rfl
    obtain ⟨loads,k,z⟩ := ih t (grown_le h)
    exact ⟨_,.push m k,z.cons r⟩

theorem Cascade.deterministic (g : Cascade A S c μ p cap L hs d) :
    Deck.Unique d.child :=
  g.sound.unique.logged

end Memo
end
end FastLDMI.Blocking.Route.Pipe
