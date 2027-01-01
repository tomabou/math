import FastLDMI.Blocking.Pipe.Tier.NovelAliases

/-! An edge of a pair at the next stage is accounted as soon as its two nonzero endpoints are transmitted. -/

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


namespace Novel
variable {O P₀ Z₀ : Finset X} {w₀ w₁ : ℕ}

structure Reader (I X : Type) [LinearOrder I] [LinearOrder X] where
  next : Machine I X
  wire : Ports X
  S : Finset I
  L : Finset I
  U : Finset I

namespace Reader
variable (r : Reader I X)

def pack (ms : List (Mail X I K)) := readMail r.wire r.next r.S r.L ms
def name := r.wire.rename r.next (r.L \ r.S)
def start := entrants r.next (r.L \ r.S) r.U r.wire
def seen (ms : List (Mail X I K)) := labels r.start (r.pack ms)
def amount (Z : Finset X) (ms : List (Mail X I K)) :=
  pairs r.start (r.pack ms) + (Z.image r.name \ r.seen ms).card

omit [Fintype I]
theorem pack_append :
    r.pack (ms ++ ns) = r.pack ms ++ r.pack ns := by
  simp only [pack,readMail,List.filter_append,List.map_append]

theorem seen_append :
    r.seen (ms ++ ns) = labels (r.seen ms) (r.pack ns) := by
  rw [seen,pack_append,labels_add];rfl

theorem amount_append :
    r.amount Z (ms ++ ns) = pairs r.start (r.pack ms) + pairs (r.seen ms) (r.pack ns) +
      (Z.image r.name \ labels (r.seen ms) (r.pack ns)).card := by
  rw [amount,seen_append,pack_append,pairs_add];rfl

theorem sent (p : ∀ j ∈ ns, j.anchor ∈ Z)
    (j : Packet I X K) (t : j ∈ r.pack ns) : j.b ∈ Z.image r.name := by
  obtain ⟨v,k,rfl⟩ := List.mem_map.mp t
  exact mem_image_of_mem r.name (p _ (List.mem_filter.mp k).1)

theorem cheap (p : ∀ j ∈ ns, j.anchor ∈ Z) :
    r.amount Z (ms ++ ns) ≤ r.amount Z ms := by
  have w := remove_many (F:=r.seen ms) (r.sent p)
  rw [amount_append,amount,Nat.add_assoc]
  exact Nat.add_le_add_left w _

end Reader

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

