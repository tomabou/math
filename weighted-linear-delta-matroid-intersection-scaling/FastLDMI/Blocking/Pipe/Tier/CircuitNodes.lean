import FastLDMI.Blocking.Pipe.Tier.CircuitMask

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

theorem singleton_value (p : Pad I) (i : I) :
    (p.singleton i).image p.next = {i} := p.newest (.atom i) trivial

theorem branch (p : Pad I) (h : R.Admits ψ) (a : i ∈ R.vertices) :
    Mask R (p.singleton i) p.next (fiber R.vertices ψ i) := by
  have b := singleton_value p i
  refine ⟨Nat.lt_succ_self _,filter_subset _ _,?_,?_⟩
  · rw [b];exact singleton_subset_iff.mpr (self_fiber a)
  intro χ k
  rw [b]; exact atom (h χ k) a

theorem unite (a : Mask R p n U) (b : Mask R p m V) :
    p.Ext (p.unite n m) ∧ (p.unite n m).next = p.next+1 ∧
      Mask R (p.unite n m) p.next (U ∪ V) := by
  have h := And.intro a.valid b.valid
  rw [Pad.unite,dif_pos h]
  have t : (p.append (.join n m) h).image p.next = p.image n ∪ p.image m :=
    p.newest (.join n m) h
  refine ⟨p.append_ext _ _,rfl,Nat.lt_succ_self _,union_subset a.sub b.sub,?_,?_⟩
  · rw [t];exact union_subset_union a.part b.part
  intro χ k
  rw [t,image_union,image_union,a.accurate χ k,b.accurate χ k]

/-- A row that has never been updated retains its original label.
Its atom is only emitted when that row is first needed. -/
inductive Pointer (I : Type)
  | pin (i : I)
  | ref (n : ℕ)

inductive Describes (R : Frame I) (p : Pad I) :
    Pointer I → Finset I → Prop
  | pin {i U} : i ∈ U → U ⊆ R.vertices →
      (∀ χ, R.allow χ → SameClass χ U) → Describes R p (.pin i) U
  | ref {n U} : Mask R p n U → Describes R p (.ref n) U

theorem Describes.grow {t : Pointer I} (v : Describes R p t U) (g : p.Ext p') :
    Describes R p' t U := by
  cases v with
  | pin a b c => exact .pin a b c
  | ref h => exact .ref (h.grow g)

theorem Describes.later {t : Pointer I} (v : Describes R p t U) (s : R.Refines R') :
    Describes R' p t U := by
  cases v with
  | pin a b c => exact .pin a (b.trans s.contains) (fun χ h => c χ (s.accepts h))
  | ref h => exact .ref (h.later s)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
