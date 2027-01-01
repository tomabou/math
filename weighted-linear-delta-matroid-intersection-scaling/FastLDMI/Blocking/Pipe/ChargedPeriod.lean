import FastLDMI.Blocking.Pipe.Statement

/-! From a single actual stream to a bounded statement, without changing the winning plan or payment set. -/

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

theorem Actual.billed (g : f₀.valid) (r : Frame.Prepared f₀ f₁)
    (b : c.base = f₁.color)
    (m : Frame.Change f₁ out f₂ P n₀)
    (e : Actual f₁.A f₁.S f₁.L c μ p cap hs out) :
    f₂.valid ∧ ∃ loads,
      Traversed f₁.A f₁.S c μ p cap f₁.L (invoices f₁.rows f₁.color out.paid)
        (2 * out.size) hs d out.next out.paid out.winner.isSome loads ∧
      Statement.Bounded hs.length f₀.reserve f₂.reserve (statement f₀ f₁ out P n₀ loads) := by
  obtain ⟨v,loads,t,k⟩ := e
  rw [b] at v t k
  obtain ⟨y,l,_⟩ := m.solved (r.valid g) v
  refine ⟨y,loads,t,k.1,m.price g r v,k.2.2,?_,l⟩
  intro z h
  have x : (statement f₀ f₁ out P n₀ loads).volume =
      out.volume f₁.rows f₁.color hs.length := by
    simp [Statement.volume,statement,k.1,Ending.volume]
  rw [x]
  exact k.2.1 _ h

theorem Bank.billed {out₀ : Bank.Schedule (D₀:=D₀) o f₁.A f₁.S f₁.L f₁.color width depth cap}
    (g : f₀.valid) (r : Frame.Prepared f₀ f₁)
    (w : Fintype.card I ≤ width * depth)
    (n : 2 * Fintype.card I + 2 * bids.length + depth ≤ cap)
    (q : Bank.Period o f₁.A f₁.S f₁.L f₁.color width depth cap bids out₀)
    (m : Frame.Change f₁ out₀ f₂ P n₀) :
    f₂.valid ∧ ∃ loads,
      Traversed f₁.A f₁.S (Bank.machine o f₁.color cap) (Bank.list _ cap) (Bank.ports _ cap)
        cap f₁.L (invoices f₁.rows f₁.color out₀.paid) (2 * out₀.size)
        (Bank.rows f₁.rows width depth) (Bank.program o f₁.A f₁.S f₁.L f₁.color width depth cap)
        out₀.next out₀.paid out₀.winner.isSome loads ∧
      Statement.Bounded depth f₀.reserve f₂.reserve (statement f₀ f₁ out₀ P n₀ loads) := by
  obtain ⟨h,v⟩ := r.valid g
  obtain ⟨t,_,a,_,_,_,u⟩ := Bank.period h v w n o
  obtain rfl := u _ q
  have e := a.billed g r rfl m
  rw [Bank.rows_length] at e
  exact e

end Memo
end
end FastLDMI.Blocking.Route.Pipe
