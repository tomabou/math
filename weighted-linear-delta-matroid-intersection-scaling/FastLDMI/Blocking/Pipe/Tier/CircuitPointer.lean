import FastLDMI.Blocking.Pipe.Tier.CircuitNodes

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
set_option synthInstance.maxSize 1800

variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V W : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ χ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v l r : ℕ}

variable {p p' p'' : Pad I} {R R' R'' : Frame I}

def follow (p : Pad I) : Pointer I → Pad I × ℕ
  | .pin i => (p.singleton i,p.next)
  | .ref a => (p,a)

theorem Describes.follow_ok {z : Pointer I} (a : Describes R p z U) :
    p.Ext (follow p z).1 ∧ (follow p z).1.next ≤ p.next + 1 ∧
      Mask R (follow p z).1 (follow p z).2 U := by
  cases a with
  | ref b => exact ⟨.refl _,Nat.le_succ _,b⟩
  | @pin i U h k y =>
    change p.Ext (p.singleton i) ∧ (p.singleton i).next ≤ _ ∧ Mask _ (p.singleton i) p.next _
    refine ⟨p.append_ext _ _,le_rfl,Nat.lt_succ_self _,k,?_,?_⟩
    · rw [singleton_value];exact singleton_subset_iff.mpr h
    intro χ g
    rw [singleton_value]
    refine Subset.antisymm (image_mono χ (singleton_subset_iff.mpr h)) ?_
    intro b t
    obtain ⟨j,v,rfl⟩ := mem_image.mp t
    exact mem_image.mpr ⟨i,mem_singleton_self i,y χ g i h j v⟩

def initial (T : Finset I) (φ : I → I) (i : I) : Pointer I :=
  if φ i ∈ T ∧ φ (φ i) = φ i then .pin (φ i) else .ref 0

variable [Fintype I]

theorem initial_ok (p : Pad I) (g : Palette A S L φ) (y : R.vertices = L \ S)
    (b : R.Admits φ) (i : I) :
    Describes R p (initial (L \ S) φ i) (fiber (L \ S) φ i) := by
  unfold initial
  split
  next k =>
    refine .pin (in_fiber.mpr k) ?_ ?_
    · rw [y];exact filter_subset _ _
    intro χ h u t v l
    have e := b χ h
    rw [y] at e
    exact e u (in_fiber.mp t).1 v (in_fiber.mp l).1
      ((in_fiber.mp t).2.trans (in_fiber.mp l).2.symm)
  next k =>
    have t : fiber (L \ S) φ i = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j l
      obtain ⟨v,c⟩ := in_fiber.mp l
      exact k (c ▸ (show φ j ∈ L \ S ∧ φ (φ j) = φ j from ⟨g.root v,g.fixed v⟩))
    rw [t]
    exact .ref (.zero ..)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
