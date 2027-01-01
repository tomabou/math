import FastLDMI.Blocking.Pipe.Bands

/-! All choices of bank sizes and row cuts are explicit, including empty input. -/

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

def rows (T : Finset I) (width depth : ℕ) :=
  clipped T (slabs I width depth)

theorem rows_size (m : H ∈ rows T width depth) : H.card ≤ width := by
  obtain ⟨U,h,rfl⟩ := List.mem_map.mp m
  have k : U.card ≤ width := by
    clear m
    induction depth with
    | zero => contradiction
    | succ k ih =>
      rcases List.mem_cons.mp h with rfl|p
      · exact slab_size
      exact ih p
  exact (card_le_card inter_subset_left).trans k

theorem rows_length : (rows T width depth).length = depth := by
  simp only [rows,clipped,List.length_map]
  induction depth <;> simp_all [slabs]

theorem rows_ok (v : Fintype.card I ≤ width * depth) :
    Chopped T (rows T width depth) :=
  chopped.clipped (fun i _ => in_lower.mpr ((rank i).isLt.trans_le v))

def program (o : Arms.Dag.Order I) (A : I → I → K) (S L : Finset I)
    (base : I → I) (width depth cap : ℕ) : Link (Label (Fintype.card I) cap) I K :=
  cascade A S (machine o base cap) (list _ cap) (ports _ cap) L
    (rows (L \ S) width depth)

theorem program_valid (h : Guide A S L) (v : Palette A S L base)
    (w : Fintype.card I ≤ width * depth) :
    Cascade A S (machine o base cap) (list _ cap) (ports _ cap) cap L
      (rows (L \ S) width depth) (program o A S L base width depth cap) :=
  valid h v (rows_ok w)

end Bank
end Memo
end
end FastLDMI.Blocking.Route.Pipe
