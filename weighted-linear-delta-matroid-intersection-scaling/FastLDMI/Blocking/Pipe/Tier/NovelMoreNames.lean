import FastLDMI.Blocking.Pipe.Tier.NovelReserve

/-! Allow a stage to treat the copied ordinary labels in its own slab as unmentioned. Each such first mention costs at most one additional pair. -/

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

omit [Fintype I]

theorem increase_pairs :
    pairs F qs ≤ pairs (F ∪ G) qs + (((labels F qs) \ F) ∩ G).card := by
  induction qs generalizing F with
  | nil => rw [pairs];omega
  | cons j qs ih =>
    have sub : ((labels (j.names F) qs) \ j.names F) ∩ G ⊆
        ((labels (j.names F) qs) \ F) ∩ G :=
      inter_subset_inter (sdiff_subset_sdiff Subset.rfl Packet.enlarges) Subset.rfl
    have v := ih (F:=j.names F)
    rw [pairs,pairs,labels_cons,show j.names (F ∪ G) = j.names F ∪ G by
      simp only [Packet.names,insert_union]]
    by_cases n : first F j ≤ first (F ∪ G) j
    · have := card_le_card sub
      omega
    have m : ∃ e ∈ j.names F, e ∉ F ∧ e ∈ G := by
      by_cases a : j.a ∉ F ∧ j.b ∉ F
      · by_cases h : j.a ∈ G
        · exact ⟨_,Packet.left,a.1,h⟩
        by_cases k : j.b ∈ G
        · exact ⟨_,Packet.right,a.2,k⟩
        exfalso;apply n;simp [first,a,h,k]
      exfalso;apply n;rw [first,if_neg a];omega
    obtain ⟨e,x,y,z⟩ := m
    have m₁ := mem_inter.mpr ⟨mem_sdiff.mpr ⟨labels_mono (qs:=qs) x,y⟩,z⟩
    have m₂ : e ∉ ((labels (j.names F) qs) \ j.names F) ∩ G :=
      fun t => (mem_sdiff.mp (mem_inter.mp t).1).2 x
    have t := card_le_card (insert_subset m₁ sub)
    rw [card_insert_of_notMem m₂] at t
    have := first_le (F:=F) (j:=j)
    omega

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

