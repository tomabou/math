import FastLDMI.Blocking.Pipe.SlotBank

/-! The numeric intervals for ordinary slots and the spare list occupy the initial block. -/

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

theorem fresh_injective : Function.Injective (fresh n cap) := by
  intro i j e
  have f := congrArg Fin.val e
  simp [fresh] at f
  exact Fin.ext f

theorem list_nodup : (list n cap).Nodup :=
  (List.nodup_finRange _).map fresh_injective

theorem list_length : (list n cap).length = spare n cap := by simp [list]

theorem fresh_mem (i : Fin (spare n cap)) : fresh n cap i ∈ list n cap :=
  List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩

theorem listed {e : Label n cap} (h : e ∈ list n cap) :
    n ≤ e.val ∧ e.val < block n cap := by
  obtain ⟨i,m,rfl⟩ := List.mem_map.mp h
  simp only [fresh,block]
  omega

theorem reverse : StrictAnti (machine o base cap).ord := by
  intro i j h
  exact Fin.rev_strictAnti (rank_strict h)

variable {slot : Label (Fintype.card I) cap}

theorem index (h : slot ∈ univ.image (machine o base cap).ord) :
    slot.val < Fintype.card I := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact (rank i).rev.isLt

theorem within (v : transmitted (machine o base cap) univ (list _ cap) slot) :
    slot.val < block (Fintype.card I) cap := by
  rcases v with t|t
  · exact (index t).trans_le (Nat.le_add_right ..)
  exact (listed t).2

theorem outside (v : block (Fintype.card I) cap ≤ slot.val) :
    TerminalSlot (machine o base cap) univ (list _ cap) slot :=
  ⟨fun m => (not_lt_of_ge v) ((index m).trans_le (Nat.le_add_right ..)),
    fun m => (not_lt_of_ge v) (listed m).2⟩

end Bank
end Memo
end
end FastLDMI.Blocking.Route.Pipe
