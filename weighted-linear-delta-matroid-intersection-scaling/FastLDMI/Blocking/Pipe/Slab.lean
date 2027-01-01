import FastLDMI.Blocking.Pipe.StageCuts

/-! Restriction to the preceding ordinary rows preserves the very same period palette and retrospective active roots. -/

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

def Machine.slab (c : Machine I X) (H : Finset I) := {c with H := H}

theorem earlier_rows : (L \ H) \ S = (L \ S) \ H := by
  ext i
  simp only [mem_sdiff]
  tauto

theorem PaletteStable (h : Guide A S L) (p : Palette A S L φ)
    (g : Scheme (L \ S) H φ A) : Palette A S (L \ H) φ := by
  have v := earlier h g
  constructor
  · intro i m
    rw [earlier_rows] at m ⊢
    obtain ⟨a,n⟩ := mem_sdiff.mp m
    have b : φ i ∉ H := fun u => n (g.final _ u _ a (p.low _ a))
    exact in_fiber.mpr ⟨mem_sdiff.mpr ⟨p.root a,b⟩,p.fixed a⟩
  · intro i m
    rw [earlier_rows] at m
    exact p.low _ (mem_sdiff.mp m).1
  intro i m
  rw [earlier_rows] at m
  obtain ⟨a,n⟩ := mem_sdiff.mp m
  obtain ⟨f,t⟩ := p.valid _ a
  have e : fiber ((L \ H) \ S) φ i = fiber (L \ S) φ i ∩ (L \ H) := by
    ext j
    simp only [in_fiber,mem_inter,mem_sdiff]
    tauto
  rw [e]
  exact ⟨_,t.crop h v ⟨i,mem_inter.mpr ⟨self_fiber a,
    mem_sdiff.mpr ⟨(mem_sdiff.mp a).1,n⟩⟩⟩⟩

def Covered (base : I → I) (T U R : Finset I) :=
  ∀ i ∈ R, i ∈ T → base i ∈ U

theorem Covered.required (d : Covered c.base T U R) (h : c.H ⊆ T) :
    Required c (U.image c.ord) R := fun _ m g => mem_image_of_mem _ (d _ m (h g))

theorem Covered.earlier (d : Covered φ T U R)
    (g : Scheme T H φ A) (r : V ⊆ R) :
    Covered φ (T \ H) (U \ H) V := by
  intro i m w
  obtain ⟨a,n⟩ := mem_sdiff.mp w
  exact mem_sdiff.mpr ⟨d _ (r m) a,fun z => n (g.final _ z _ a (g.roots _ a).2.2)⟩

theorem Native.earlier (d : Native c T U) :
    Native c (T \ H) (U \ H) :=
  ⟨sdiff_subset_sdiff d.1 Subset.rfl,fun _ v => d.2 _ (mem_sdiff.mp v).1⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
