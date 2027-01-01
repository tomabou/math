import FastLDMI.Blocking.Pipe.SlotWiring

/-! An explicit descending rectangular decomposition of the row axis. -/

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

def lower (I : Type) [Fintype I] [LinearOrder I] (n : ℕ) :=
  (univ : Finset I).filter (fun i => (rank i).val < n)

def slab (I : Type) [Fintype I] [LinearOrder I] (width level : ℕ) :=
  lower I (width * (level + 1)) \ lower I (width * level)

def slabs (I : Type) [Fintype I] [LinearOrder I] (width : ℕ) :
    ℕ → List (Finset I)
  | 0 => []
  | level + 1 => slab I width level :: slabs I width level

theorem in_lower : i ∈ lower I n ↔ (rank i).val < n := by simp [lower]

theorem in_slab : i ∈ slab I width depth ↔
    (rank i).val < width * (depth + 1) ∧ width * depth ≤ (rank i).val := by
  rw [slab,mem_sdiff,in_lower,in_lower,not_lt]

theorem slab_size : (slab I width depth).card ≤ width := by
  apply le_trans _ (card_range width).le
  apply card_le_card_of_injOn (t:=range width) (fun i => (rank i).val - width * depth)
  · intro i h
    have z := in_slab.mp h
    rw [Nat.mul_succ] at z
    exact mem_range.mpr (by dsimp;omega)
  intro i hi j hj e
  have x := (in_slab.mp hi).2
  have y := (in_slab.mp hj).2
  apply rank_strict.injective
  apply Fin.ext
  dsimp at e
  omega

theorem chopped : Chopped (lower I (width * depth)) (slabs I width depth) := by
  induction depth with
  | zero =>
    have h : lower I (width * 0) = ∅ := by ext i;simp [in_lower]
    rw [h];exact .nil
  | succ k ih =>
    rw [slabs]
    refine .cons ⟨sdiff_subset,?_⟩ ?_
    · intro i m j r q
      exact in_slab.mpr ⟨in_lower.mp r,
        ((in_slab.mp m).2.trans (rank_strict.monotone q))⟩
    have e : lower I (width * (k + 1)) \ slab I width k = lower I (width*k) := by
      ext i
      rw [mem_sdiff,in_lower,in_slab,in_lower,Nat.mul_succ]
      omega
    rw [e]
    exact ih

end Bank
end Memo
end
end FastLDMI.Blocking.Route.Pipe
