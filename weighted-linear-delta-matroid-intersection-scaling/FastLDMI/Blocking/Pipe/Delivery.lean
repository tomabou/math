import FastLDMI.Blocking.Pipe.Authority

/-! Every request in a depth-first traversal has a stable, explicitly authorised tag. -/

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

open Deck
theorem Deck.Walk.deliveries (g : Good A S L δ.H okay step)
    (l : Orderly (L \ S) δ)
    (p : Walk δ L step b₀ y₀ tag x b₁ y₁ ans R tr)
    (w : Sound A S L δ b₀) (v : okay y₀)
    (s : Ledger δ.ord δ.root (L \ S) F δ.marked b₀ courier y₀)
    (a : Eligible δ.ord δ.root (L \ S) F δ.anchor)
    (b : Exportable δ.ord (L \ S) F δ.anchor)
    (t : Adverts δ.ord (L \ S) F δ.marked b₀ tag x)
    (r : ∀ i ∈ R, i ∈ δ.H → δ.ord (δ.root i) ∈ F) :
    Ledger δ.ord δ.root (L \ S) F δ.marked b₁ courier y₁ := by
  induction p with
  | done z c => exact s.commit w a b t c
  | win z d ih =>
    have m := (scan_some z).1
    have h := s.choice w l m (r _ (mem_insert_self ..) m)
    exact ih w v s h.2 (fun _ n => r _ (mem_insert_of_mem n))
  | @loss c d e y tag x u y' i p R W tr st z f k ih jh =>
    have m := (scan_some z).1
    have h := s.choice w l m (r _ (mem_insert_self ..) m)
    have q := f.valid g w v
    have s₁ := ih w v s h.2 (fun _ n => r _ (mem_insert_of_mem (mem_union_left _ n)))
    obtain ⟨w₁,_,_⟩ := returned w m f.persists q
    exact jh w₁ q.state (s₁.resume w f.persists m a h.1)
      (t.mono w.earlier (f.persists.chain Persists.link))
      (fun _ n => r _ (mem_insert_of_mem (mem_union_right _ n)))

end Memo
end
end FastLDMI.Blocking.Route.Pipe
