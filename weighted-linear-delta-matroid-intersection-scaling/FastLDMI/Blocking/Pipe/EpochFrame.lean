import FastLDMI.Blocking.Pipe.Growing

/-! A persistent color partition carried from one fixed virtual table to the next. New positions are inserted before the next root scan. -/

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

variable {D₀ : Type} {stamp : ℕ → X} {v₀ v₁ v₂ : d.Queue}

variable {bid : Bid D₀ I K} {bids failed pending : List (Bid D₀ I K)}

variable {out out' : Ending D₀ d} {hit : Hit D₀ I K}

structure Frame (I K : Type) where
  A : I → I → K
  S : Finset I
  L : Finset I
  color : I → I

namespace Frame
variable {f₀ f₁ f₂ : Frame I K}

def valid (f : Frame I K) := Guide f.A f.S f.L ∧ Palette f.A f.S f.L f.color
def rows (f : Frame I K) := f.L \ f.S
def reserve (f : Frame I K) := balance f.rows f.color
def added (f t : Frame I K) := (t.rows \ f.rows).card

structure Prepared (f t : Frame I K) : Prop where
  sources : t.S = f.S
  grew : Grows f.A t.A f.S f.L t.L
  colors : t.color = renew f.rows t.rows f.color

theorem Prepared.valid (a : Prepared f₀ f₁) (g : f₀.valid) : f₁.valid := by
  unfold Frame.valid
  rw [a.colors,rows,rows,a.sources]
  exact ⟨a.grew.guide,a.grew.palette g.2⟩

theorem Prepared.reserve (a : Prepared f₀ f₁) :
    f₁.reserve ≤ f₀.reserve + 2 * f₀.added f₁ := by
  unfold Frame.reserve added
  rw [a.colors]
  exact balance_grow

def renewAt (f : Frame I K) (color : I → I) (B : I → I → K)
    (S L : Finset I) : Frame I K :=
  ⟨B,S,L,renew f.rows (L \ S) color⟩

inductive Change (f : Frame I K) (out : Ending D₀ d) :
    Frame I K → Finset I → ℕ → Prop where
  | crop {R} : out.winner = none → Prefix f.A f.S f.L R →
      Change f out (f.renewAt out.colors f.A f.S R) ∅ 0
  | update {a P n B D T R} :
      Award f.A f.S f.L out a P n →
      Dual f.A f.S P a.request.x a.request.y D →
      Evolve f.A B D f.S f.L P T R → R \ T ⊆ f.rows →
      Change f out (f.renewAt out.colors B T R) P n

end Frame

end Memo
end
end FastLDMI.Blocking.Route.Pipe
