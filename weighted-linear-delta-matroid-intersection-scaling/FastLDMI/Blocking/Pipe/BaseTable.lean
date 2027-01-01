import FastLDMI.Blocking.Pipe.FlowReceipt

/-! Ordinary slots for an arbitrary statically indexed stage. Slot data outside the ordinary range are unused. -/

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

def rowTable {B : Type} (ord : I → X) (v : I → B) (empty : X → B) (a : X) : B :=
  letI : Decidable (∃ i, ord i = a) := Classical.propDecidable _
  if p : ∃ i, ord i = a then v p.choose else empty a

theorem rowTable_get {B : Type} {v : I → B} {empty : X → B} (h : Function.Injective ord) :
    rowTable ord v empty (ord i) = v i := by
  have p : ∃ j, ord j = ord i := ⟨i,rfl⟩
  rw [rowTable,dif_pos p,h p.choose_spec]

def Machine.baseTable (c : Machine I X) (T : Finset I) (A : I → I → K) :
    Memo X I K where
  used := T.image c.ord
  val := rowTable c.ord A (fun _ => 0)
  key := rowTable c.ord (c.ord ∘ c.base) id
  mask := rowTable c.ord (fiber T c.base) (fun _ => ∅)

theorem Machine.base_tracks (s : Scheme T c.H c.base A) (o : StrictAnti c.ord) :
    Tracks A T c.base c.ord (c.baseTable T A) := by
  refine ⟨fun _ n => ⟨mem_image_of_mem _ n,by simp only [Machine.baseTable,rowTable_get o.injective]⟩,?_,?_⟩
  · intro i m
    simp only [hold,Machine.baseTable,rowTable_get o.injective,Function.comp_apply]
    exact in_fiber.mpr ⟨m,(s.roots _ m).2.1.symm⟩
  intro i m
  simp only [Machine.baseTable,rowTable_get o.injective,Function.comp_apply]
  exact congrArg c.ord (s.roots _ m).2.1.symm

theorem Machine.base_valid (h : Guide A S L) (p : Palette A S L c.base)
    (o : StrictAnti c.ord) : Valid A S L (c.baseTable (L \ S) A) := by
  constructor
  · intro i m
    obtain ⟨j,n,rfl⟩ := mem_image.mp m
    simp only [Machine.baseTable,rowTable_get o.injective,Function.comp_apply]
    exact mem_image_of_mem _ (p.root n)
  · intro i m
    obtain ⟨j,n,rfl⟩ := mem_image.mp m
    simp only [Machine.baseTable,rowTable_get o.injective]
    exact h.field _ n
  intro i m j n e
  obtain ⟨k,v,rfl⟩ := mem_image.mp m
  obtain ⟨l,w,rfl⟩ := mem_image.mp n
  simp only [Machine.baseTable,rowTable_get o.injective,Function.comp_apply] at e
  have u := o.injective e
  obtain ⟨z,d⟩ := p.valid k v
  simp only [hold,Machine.baseTable,rowTable_get o.injective,Function.comp_apply]
  rw [fiber_same (p.fixed v)]
  exact ⟨_,d,d.one _ (self_fiber v),d.one _ (in_fiber.mpr ⟨w,u.symm⟩)⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
