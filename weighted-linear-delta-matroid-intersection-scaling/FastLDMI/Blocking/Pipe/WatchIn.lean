import FastLDMI.Blocking.Pipe.GateB

/-! The permission invariant at input checkpoints, including skipped preorder segments. -/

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

variable {j : Packet I X K} {z₀ z₁ : X → X}
    {sl : Lane I K} {tree : Lane.Tree I}

open Spool
namespace Conveyor
omit [Fintype I]

variable {sz sz₁ sz₂ : List (Chit I X K)} {hit : Bool}

variable {m m₁ m₂ : ActiveTape X I K} {q₀ q₁ q₂ q₃ : FullTape X Y I K}
    {a₀ a₁' a₂' : FullNotice X Y I K} {sink : Sink X Y I K}
    {J₀ J₁ J₂ : Journal X Y I K} {n : ℕ}

variable {parent : TaskB I X K} {scene : Face I X K} {trail : TrailB I X K}
    {hook : Hook I X K} {mode skip : Bool} {loan : Option (X × X)}
    {src dst via : Cursor I X K} {gas : Spool.Bill I}
    {letters : List (Mail X I K)} {drv : DriveB I X K}

variable {o₀ o₁ o₂ : List (Mail X I K)} {n₀ n₁ n₂ f₀ f₁ f₂ : ℕ}

variable {listed : Finset X} {δ : Deck I X} {b₃ : Memo X I K}
    {letter : Mail X I K}

variable {notice notice₀ notice₁ notice₂ : FullNotice X Y I K}

variable {right left : Face I X K}

variable {F₀ F₁ : Finset I}

variable {tk : Chit I X K} {cgs cgs₁ cgs₂ : List (Cargo I (Chit I X K))}
    {ep : Pulse I (Mail X I K)} {get : Chit I X K → Cursor I X K}
    {b b' : FullReceiver X Y I K} {a a' : FullArrival X Y I K}
    {qs : List (Packet I X K)} {rs : List (FullArrival X Y I K)}
    {da db : Spool.Bill I}

variable {z : Cargo I (Chit I X K)}

theorem Watch.dig {c' : Machine I X} (v : Watch T H A F₀ (.read parent m)) :
    Watch T H A (grant c' T F₀ z) (dig parent m (certify T parent.φ z)) := by
  obtain ⟨_,φ,g,h⟩ := v
  have t : under T φ (F₀ ∩ T) parent := h
  rw [t.1]
  refine ⟨?_,φ,g,under.dig (t.mono (inter_subset_inter grant_self Subset.rfl))
    _ (certified g)⟩
  cases certify T φ z <;> trivial

theorem Watch.eat {c' : Machine I X} (v : Watch T H A F₀ (.swallow parent m n V)) :
    Watch T H A (grant c' T F₀ z) (eat parent m n V (certify T parent.φ z)) := by
  obtain ⟨_,φ,g,h⟩ := v
  have t : under T φ (F₀ ∩ T) parent := h.1
  rw [t.1]
  have b : F₀ ∩ T ⊆ grant c' T F₀ z ∩ T := inter_subset_inter grant_self Subset.rfl
  refine ⟨?_,φ,g,under.swallow (t.mono b) (Subset.trans h.2 b) _ (certified g)⟩
  cases certify T φ z <;> cases n <;> trivial

theorem Watch.need (h : Watch (L \ S) H A F₀ src)
    (e : followB mode A S L c src = .need get) :
    Watch (L \ S) H A (grant c (L \ S) F₀ z)
      (get (screened (L \ S) src z)) := by
  cases src with
  | idle φ m =>
    rw [followB] at e
    cases e
    exact watch_idle h.1
  | read =>
    rw [followB] at e
    cases e
    exact h.dig
  | swallow =>
    rw [followB] at e
    cases e
    exact h.eat
  | walk =>
    rw [followB,descent] at e
    split at e <;> contradiction
  | _ => rw [followB] at e;contradiction

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
