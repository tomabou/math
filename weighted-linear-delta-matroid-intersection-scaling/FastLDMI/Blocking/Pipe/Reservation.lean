import FastLDMI.Blocking.Pipe.Catalogue

/-! The ledger grows by the distinct additional names of a packet prefix. -/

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
omit [Fintype I]

theorem Coherent.next (u : Coherent c S L F s₀ (j :: qs))
    (t : Shield (j.start s₀) s₁) (p : Stage (j.start s₀) s₁ n₀) :
    Coherent c S L (j.names F) s₁ qs := by
  refine ⟨fun _ _ v => u.fresh _ _ (show_tail v),
    fun _ _ v => (u.allow _ _ (show_tail v)).extend Packet.enlarges,?_,
    fun _ _ _ r h => u.stable _ _ _ (show_tail r) (show_tail h)⟩
  intro a x m
  have r := show_tail (j:=j) m
  have h := u.first
  exact (h.valB.admit (h.valA.admit (u.promise _ _ r)
    (fun e => u.stable _ _ _ r (e.symm ▸ show_left)))
    (fun e => u.stable _ _ _ r (e.symm ▸ show_right))).shield t p

def labels (F : Finset X) (qs : List (Packet I X K)) :=
  qs.foldl (fun F j => j.names F) F

theorem labels_nil : labels (I:=I) (K:=K) F [] = F := rfl

theorem labels_cons : labels F (j :: qs) = labels (j.names F) qs := rfl

theorem labels_mono : F ⊆ labels F qs := by
  induction qs generalizing F with
  | nil => exact Subset.rfl
  | cons _ _ ih => exact Packet.enlarges.trans ih

theorem labels_one : j.names F ⊆ labels F (j :: qs) := labels_mono

theorem labels_iff {e : X} :
    e ∈ labels F qs ↔ e ∈ F ∨ ∃ x, mentioned qs e x := by
  induction qs generalizing F with
  | nil => simp [labels,mentioned]
  | cons j qs ih =>
    rw [labels_cons,ih]
    simp only [Packet.names,mem_insert]
    constructor
    · rintro (h|⟨x,t⟩)
      · rcases h with rfl|rfl|w
        · exact .inr ⟨_,show_right⟩
        · exact .inr ⟨_,show_left⟩
        exact .inl w
      exact .inr ⟨_,show_tail t⟩
    rintro (h|⟨x,z,t,p⟩)
    · exact .inl (.inr (.inr h))
    rcases List.mem_cons.mp t with rfl|m
    · rcases p with ⟨v,_⟩|⟨w,_⟩
      · exact .inl (.inr (.inl v))
      exact .inl (.inl w)
    exact .inr ⟨_,_,m,p⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
