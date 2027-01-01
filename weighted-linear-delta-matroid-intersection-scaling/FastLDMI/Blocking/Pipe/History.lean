import FastLDMI.Blocking.Pipe.ChargedPeriod

/-! Telescoping volume and mark bounds across a sequence of charged periods. -/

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

inductive History (depth : ℕ) : ℕ → ℕ → List Statement → Prop where
  | nil {x} : History depth x x []
  | cons {a b c x l} : Statement.Bounded depth a b x →
      History depth b c l → History depth a c (x :: l)

variable {l : List Statement} {start₀ finish₀ : ℕ}

def amount (l : List Statement) (f : Statement → ℕ) := (l.map f).sum

structure Totals (depth start₀ finish₀ : ℕ) (l : List Statement) : Prop where
  price : amount l Statement.roots + finish₀ ≤
    start₀ + 2 * amount l Statement.inserted + amount l Statement.requests
  volume : amount l Statement.volume = 2 * amount l Statement.roots +
    2 * amount l Statement.requests + l.length * depth
  marks : amount l Statement.marks ≤ amount l Statement.inserted +
    amount l Statement.requests + 5 * amount l Statement.roots
  paths : amount l Statement.fetched ≤ amount l Statement.pivots
  line : ∀ k, amount l (fun x => (x.line k).events) ≤
    93 * amount l Statement.volume + 36 * l.length

theorem amount_cons {x : Statement} {f : Statement → ℕ} :
    amount (x :: l) f = f x + amount l f := by simp [amount]

theorem History.totals (h : History depth start₀ finish₀ l) : Totals depth start₀ finish₀ l := by
  induction h with
  | nil =>
    constructor <;> simp [amount]
  | @cons a b c x l m _ ih =>
    obtain ⟨v,e,j,p,r⟩ := ih
    constructor
    · have q := m.paid
      simp only [amount_cons]
      omega
    · rw [amount_cons,amount_cons,amount_cons,e,List.length_cons,Nat.succ_mul l.length depth]
      unfold Statement.volume
      rw [m.depth_eq]
      omega
    · have q := m.marked
      simp only [amount_cons,Statement.marks]
      omega
    · rw [amount_cons,amount_cons]
      exact Nat.add_le_add m.path p
    intro k
    have u := r k
    have i := m.line k
    rw [amount_cons,amount_cons,List.length_cons]
    omega

end Memo
end
end FastLDMI.Blocking.Route.Pipe
