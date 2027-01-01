import FastLDMI.Blocking.Pipe.BaseTable

/-! Initialization of ordinary palette, provisional partition, public labels and reserve names. -/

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
omit [Fintype I]

def Machine.launch (c : Machine I X) (T : Finset I) (A : I → I → K)
    (s : Y) (spare : List X) : Receiver X I K Y :=
  ⟨⟨c.baseTable T A,(T \ c.H).image c.ord,s,spare⟩,c.base,c.base,id⟩

structure Layout (c : Machine I X) (T : Finset I) (n : ℕ) (μ : List X) : Prop where
  order : StrictAnti c.ord
  slots : μ.Nodup
  free : ∀ a ∈ μ, a ∉ T.image c.ord
  spare : 4 * (anchors c.H c.base T).card + 6 + 6 * n ≤ μ.length

structure Seeded (A : I → I → K) (S L : Finset I) (c : Machine I X)
    (n : ℕ) (μ : List X) : Prop extends Layout c (L \ S) n μ where
  guide : Guide A S L
  scheme : Scheme (L \ S) c.H c.base A
  palette : Palette A S L c.base

theorem Seeded.start (p : Seeded A S L c n₀ μ) (g : okay y₀) :
    Receptive A S L c okay (c.launch (L \ S) A y₀ μ) := by
  refine ⟨?_,⟨p.scheme,p.palette,.refl _ _⟩,.start⟩
  refine ⟨p.guide,p.scheme,Machine.base_valid p.guide p.palette p.order,
    Machine.base_tracks p.scheme p.order,?_,fun _ v => mem_image_of_mem _ v,
    p.free,p.slots,g⟩
  intro a m
  obtain ⟨i,v,rfl⟩ := mem_image.mp m
  obtain ⟨w,h⟩ := mem_sdiff.mp v
  refine ⟨mem_image_of_mem _ w,?_⟩
  simp only [Machine.launch,Machine.baseTable,rowTable_get p.order.injective]
  exact p.scheme.suffix _ w h

theorem Layout.ready (p : Layout c T n₀ μ) (n : F.card ≤ n₀) :
    Space c T n₀ (c.launch T A y₀ μ) F := by
  refine ⟨n,le_trans (Nat.add_le_add_left ?_ _) p.spare⟩
  apply Nat.mul_le_mul_left
  have e := regions_le (z₀:=(c.launch T A y₀ μ).gate) (F:=F)
  omega

theorem Machine.base_catalog (o : StrictAnti c.ord) :
    Catalog c.ord c.base T F (c.baseTable T A) := by
  intro a m v b n e j h y
  obtain ⟨i,w,rfl⟩ := mem_image.mp m
  subst b
  simp only [Machine.baseTable,rowTable_get o.injective,Function.comp_apply] at e
  rw [e]
  exact v _ w rfl

end Memo
end
end FastLDMI.Blocking.Route.Pipe
