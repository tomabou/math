import FastLDMI.Blocking.Pipe.DP2

/-! Slabs of ordinary rows, in descending order. Empty slabs are permitted, including after deletions. -/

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
omit [Fintype I]

def FinalSlab (T H : Finset I) :=
  H ⊆ T ∧ ∀ i ∈ H, ∀ j ∈ T, i ≤ j → j ∈ H

inductive Chopped : Finset I → List (Finset I) → Prop where
  | nil : Chopped ∅ []
  | cons {T H hs} : FinalSlab T H → Chopped (T \ H) hs → Chopped T (H :: hs)

theorem FinalSlab.scheme (a : FinalSlab (L \ S) H) (h : Guide A S L)
    (f : Palette A S L φ) : Scheme (L \ S) H φ A := by
  refine ⟨a.1,fun _ m => ⟨f.root m,f.fixed m,f.low _ m⟩,h.upper,?_,a.2⟩
  intro i m t j z
  exact h.upper i j (le_of_not_ge fun v => t (a.2 _ z _ m v))

def clipped (T : Finset I) (hs : List (Finset I)) := hs.map fun H => H ∩ T

theorem Chopped.sub (p : Chopped T hs) (w : H ∈ hs) : H ⊆ T := by
  induction p with
  | nil => contradiction
  | cons m _ ih =>
    rcases List.mem_cons.mp w with rfl|r
    · exact m.1
    exact (ih r).trans sdiff_subset

theorem Chopped.clipped (p : Chopped T hs) (g : U ⊆ T) :
    Chopped U (clipped U hs) := by
  induction p generalizing U with
  | nil =>
    rw [subset_empty.mp g]
    exact .nil
  | @cons T H hs k t ih =>
    have v : U \ (H ∩ U) ⊆ T \ H := by
      intro i n
      obtain ⟨x,y⟩ := mem_sdiff.mp n
      exact mem_sdiff.mpr ⟨g x,fun z => y (mem_inter.mpr ⟨z,x⟩)⟩
    have l := ih v
    have eq : clipped (U \ (H ∩ U)) hs = clipped U hs := by
      apply List.map_congr_left
      intro B w
      have s : B ⊆ T \ H := t.sub w
      ext i
      simp only [mem_inter,mem_sdiff]
      have c : i ∈ B → i ∉ H := fun h => (mem_sdiff.mp (s h)).2
      tauto
    rw [eq] at l
    exact .cons ⟨inter_subset_right,fun i m j n z =>
      mem_inter.mpr ⟨k.2 _ (mem_inter.mp m).1 _ (g n) z,n⟩⟩ l

end Memo
end
end FastLDMI.Blocking.Route.Pipe
