import FastLDMI.Blocking.Pipe.InOut

/-! The preferred name of an internal row is already in scope. No other ordinary row can enter through a proxy. -/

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
omit [Fintype I]

theorem Ledger.choice (s : Ledger δ.ord δ.root (L \ S) F δ.marked b₀ courier y₀)
    (w : Deck.Sound A S L δ b₀) (l : Orderly (L \ S) δ) (m : i ∈ δ.H)
    (f : δ.ord (δ.root i) ∈ F) :
    Eligible δ.ord δ.root (L \ S) F (δ.which b₀ i) ∧
    Adverts δ.ord (L \ S) F δ.marked b₀ (δ.proxy b₀ i) (δ.value b₀ i) := by
  have n := w.diag.later m
  have p := (w.names.ordinary _ (w.diag.roots i n).1).1
  have t := Eligible.root l.anti w.diag n f
  have a := w.choice m
  exact ⟨s.catalog _ p t _ a.1.1 (a.2.1.symm.trans (w.names.canonical _ n)),
    l.send w s.catalog p t⟩

theorem Deck.Walk.calls (r : Courier step)
    (p : Deck.Walk δ L step b₀ y₀ tag x b₁ y₁ ans R tr) :
    r.calls y₁ ≤ r.calls y₀ + tr.splits + 1 := by
  induction p with
  | done _ a => exact r.inc a
  | win z p ih =>
    rw [Lane.Tree.splits]
    omega
  | loss z p q ih jh =>
    rw [Lane.Tree.splits]
    omega

theorem Ledger.resume (s : Ledger δ.ord δ.root (L \ S) F δ.marked b₁ courier y₀)
    (h : Deck.Sound A S L δ b₀) (p : Persists b₀ b₁) (m : i ∈ δ.H)
    (a : Eligible δ.ord δ.root (L \ S) F δ.anchor)
    (d : Eligible δ.ord δ.root (L \ S) F (δ.which b₀ i)) :
    Ledger δ.ord δ.root (L \ S) F δ.marked (δ.resume i b₀ b₁) courier y₀ :=
  s.next (h.earlier.mono p) Persists.link
    (s.catalog.link (p.sub (h.choice m).1.1) (p.sub h.ready.1) d a) Subset.rfl

end Memo
end
end FastLDMI.Blocking.Route.Pipe
