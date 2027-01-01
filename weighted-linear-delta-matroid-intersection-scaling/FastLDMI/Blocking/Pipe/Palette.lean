import FastLDMI.Blocking.Pipe.Reads

/-! A palette stores one index per via position. Its root is the
earliest member, so looking up a suffix representative never moves
the search to the right. -/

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

def fiber (T : Finset I) (φ : I → I) (i : I) := T.filter (fun j => φ j = φ i)

structure Palette (A : I → I → K) (S L : Finset I) (φ : I → I) : Prop where
  first : ∀ i ∈ L \ S, φ i ∈ fiber (L \ S) φ i
  low : ∀ i ∈ L \ S, φ i ≤ i
  valid : ∀ i ∈ L \ S, ∃ p, Dye A S L (fiber (L \ S) φ i) p

omit [Fintype I]

theorem in_fiber : i ∈ fiber T φ j ↔ i ∈ T ∧ φ i = φ j := mem_filter

theorem self_fiber (m : i ∈ T) : i ∈ fiber T φ i := in_fiber.mpr ⟨m,rfl⟩

theorem fiber_same (m : φ i = φ j) : fiber T φ i = fiber T φ j := by
  simp [fiber,m]

namespace Palette

theorem init (h : Guide A S L) : Palette A S L id := by
  refine ⟨fun _ m => self_fiber m,fun _ _ => le_rfl,?_⟩
  intro i m
  have t : fiber (L \ S) id i = {i} := by ext j;simp [in_fiber];grind
  rw [t]
  exact ⟨_,h.base m⟩

theorem partition (a : Palette A S L φ) : Partition A S L (fiber (L \ S) φ) :=
  ⟨fun _ m => self_fiber m,a.valid,
    fun _ _ _ b => fiber_same (in_fiber.mp b).2⟩

theorem root (a : Palette A S L φ) (m : i ∈ L \ S) : φ i ∈ L \ S :=
  (in_fiber.mp (a.first _ m)).1

theorem fixed (a : Palette A S L φ) (m : i ∈ L \ S) : φ (φ i) = φ i :=
  (in_fiber.mp (a.first _ m)).2

theorem earliest (a : Palette A S L φ) (v : j ∈ fiber (L \ S) φ i) : φ i ≤ j :=
  (in_fiber.mp v).2 ▸ a.low j (in_fiber.mp v).1

theorem representative (h : Guide A S L) (a : Palette A S L φ) (m : i ∈ L \ S) :
    Dye A S L (fiber (L \ S) φ i) (A (φ i)) ∧
    Blank (fiber (L \ S) φ i) (A (φ i)) := by
  obtain ⟨p,d⟩ := a.valid i m
  have q := a.root m
  have k : Blank (fiber (L \ S) φ i) (A (φ i)) :=
    fun j t => h.upper _ _ (a.earliest t)
  obtain ⟨j,t,b⟩ := h.field _ q
  exact ⟨d.rebase (d.one _ (a.first i m))
    ⟨j,mem_sdiff.mpr ⟨t,fun u => b (k _ u)⟩,b⟩,k⟩

theorem entry (h : Guide A S L) (a : Palette A S L φ) (m : i ∈ L \ S) :
    Bond A S L (fiber (L \ S) φ i) (A (φ i)) (A i) :=
  Bond.make (h.field _ (a.root m)) (h.field _ m)
    ⟨_,(a.representative h m).1,Along.refl ..,
      (a.representative h m).1.one _ (self_fiber m)⟩

end Palette

end
end FastLDMI.Blocking.Route.Pipe
