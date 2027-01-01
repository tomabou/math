import FastLDMI.Blocking.Pipe.EpochAdvance

/-! Summary statistics read back from a validated period and its actual per-layer records. -/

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

variable {f₀ f₁ f₂ f₃ : Frame I K}

structure Statement where
  inserted : ℕ
  requests : ℕ
  roots : ℕ
  pivots : ℕ
  fetched : ℕ
  levels : List Census

def Statement.volume (x : Statement) := 2 * x.roots + 2 * x.requests + x.levels.length

def Statement.marks (x : Statement) :=
  x.inserted + x.requests + x.roots + (x.levels.map Census.marks).sum

def Statement.line (x : Statement) (k : ℕ) : Census :=
  x.levels[k]?.getD ⟨0,0,0,0,0⟩

def Census.events (u : Census) := u.received + u.retained + u.visits + u.sent

structure Statement.Bounded (depth before after : ℕ) (x : Statement) : Prop where
  depth_eq : x.levels.length = depth
  paid : x.roots + after ≤ before + 2 * x.inserted + x.requests
  marked : (x.levels.map Census.marks).sum ≤ 4 * x.roots
  records : ∀ v ∈ x.levels, Census.controlled x.volume v
  path : x.fetched ≤ x.pivots

def statement (f g : Frame I K) (out : Ending D₀ d) (P : Finset I)
    (n : ℕ) (levels : List Census) : Statement :=
  ⟨f.added g,out.size,(invoices g.rows g.color out.paid).card,P.card,n,levels⟩

theorem Census.events_le {v : Census} (u : Census.controlled cap v) :
    v.events ≤ 93 * cap + 36 := by
  obtain ⟨a,_,b,c,e⟩ := u
  unfold Census.events
  unfold serialBudget at a e
  omega

theorem Statement.Bounded.line {w : Statement} {b a : ℕ} (u : Statement.Bounded depth b a w)
    (k : ℕ) : (w.line k).events ≤ 93 * w.volume + 36 := by
  unfold Statement.line
  cases e : w.levels[k]? with
  | none => exact Nat.zero_le _
  | some z => exact Census.events_le (u.records _ (List.mem_of_getElem? e))

end Memo
end
end FastLDMI.Blocking.Route.Pipe
