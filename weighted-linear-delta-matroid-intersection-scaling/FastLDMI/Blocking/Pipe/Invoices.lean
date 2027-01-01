import FastLDMI.Blocking.Pipe.Banked

/-! Period pricing of requested ordinary columns. After a confirmed loss, old roots of later references either belong to the newly united block or remain available at the same label. -/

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
omit [Fintype I]

def invoices (T : Finset I) (φ : I → I) (R : Finset I) :=
  (R ∩ T).image φ

theorem invoices_native (a : Palette A S L c.base) :
    Native c (L \ S) (invoices (L \ S) c.base R) := by
  constructor
  · intro i v
    obtain ⟨j,m,rfl⟩ := mem_image.mp v
    exact a.root (mem_inter.mp m).2
  intro i v
  obtain ⟨j,m,rfl⟩ := mem_image.mp v
  exact a.fixed (mem_inter.mp m).2

theorem invoices_cover : Covered φ T (invoices T φ R) R :=
  fun _ m z => mem_image_of_mem _ (mem_inter.mpr ⟨m,z⟩)

theorem invoices_bound (r : U ⊆ W) :
    invoices T φ (U ∪ R) ⊆ W.image φ ∪ invoices T (over T φ W) R := by
  intro i m
  obtain ⟨j,h,rfl⟩ := mem_image.mp m
  obtain ⟨v,e⟩ := mem_inter.mp h
  by_cases p : φ j ∈ W.image φ
  · exact mem_union_left _ p
  have z := (mem_union.mp v).resolve_left fun k => p (mem_image_of_mem _ (r k))
  have u : j ∉ cluster T φ W := fun t => p (in_cluster.mp t).2
  exact mem_union_right _ (mem_image.mpr ⟨j,mem_inter.mpr ⟨z,e⟩,if_neg u⟩)

theorem invoices_loss (r : U ⊆ W) (v : W ⊆ T) :
    (invoices T φ (U ∪ R)).card + (T.image (over T φ W)).card ≤
      (T.image φ).card + 1 + (invoices T (over T φ W) R).card := by
  have g := (card_le_card (invoices_bound (T:=T) (φ:=φ) (R:=R) r)).trans (card_union_le ..)
  have m := merge_decrease v φ
  unfold over at *
  omega

end Memo
end
end FastLDMI.Blocking.Route.Pipe
