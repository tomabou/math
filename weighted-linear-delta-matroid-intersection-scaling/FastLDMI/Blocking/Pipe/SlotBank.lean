import FastLDMI.Blocking.Pipe.CascadeProgram

/-! An explicit linear-size axis shared by every layer, using ordinary indices and three disjoint auxiliary intervals. -/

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

namespace Bank
variable {n : ℕ}

def spare (n cap : ℕ) := 4 * n + 6 + 6 * cap
def block (n cap : ℕ) := n + spare n cap
def size (n cap : ℕ) := 2 * block n cap + serialBudget cap
abbrev Label (n cap : ℕ) := Fin (size n cap)

theorem size_eq : size n cap = 10 * n + 43 * cap + 24 := by
  unfold size block spare serialBudget
  omega

def order (n cap : ℕ) : Arms.Dag.Order (Label n cap) :=
  ⟨.fin _ ⟨0,0,0,0⟩,Fin.val,fun _ _ e => e⟩

def ordinary (cap : ℕ) (i : Fin n) : Label n cap :=
  ⟨i.rev.val,by rw [size_eq];omega⟩

def fresh (n cap : ℕ) (i : Fin (spare n cap)) : Label n cap :=
  ⟨n + i.val,by unfold size block;omega⟩

def list (n cap : ℕ) := (List.finRange (spare n cap)).map (fresh n cap)

def copies (i : Label n cap) : Label n cap :=
  if h : i.val < block n cap then
    ⟨block n cap + i.val,by unfold size;omega⟩
  else i

def numbers (n cap i : ℕ) : Label n cap :=
  if h : i < serialBudget cap then
    ⟨2 * block n cap + i,by unfold size;omega⟩
  else ⟨0,by rw [size_eq];omega⟩

def ports (n cap : ℕ) : Ports (Label n cap) := ⟨copies,numbers n cap⟩

def rank (i : I) : Fin (Fintype.card I) :=
  (univ.orderIsoOfFin (card_univ (α:=I))).symm ⟨i,mem_univ _⟩

theorem rank_strict : StrictMono (rank (I:=I)) := by
  intro i j h
  exact (univ.orderIsoOfFin (card_univ (α:=I))).symm.strictMono h

def machine (o : Arms.Dag.Order I) (base : I → I) (cap : ℕ) :
    Machine I (Label (Fintype.card I) cap) :=
  ⟨o,order _ _,∅,base,ordinary cap ∘ rank⟩

end Bank
end Memo
end
end FastLDMI.Blocking.Route.Pipe
