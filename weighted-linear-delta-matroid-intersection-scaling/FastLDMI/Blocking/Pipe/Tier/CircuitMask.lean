import FastLDMI.Blocking.Pipe.Tier.CircuitPad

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

/-- A proof context for one phase of the replay. Later phases may
enlarge the set of vertices and narrow the class of allowed color maps. -/
structure Frame (I : Type) where
  vertices : Finset I
  allow : (I → I) → Prop

variable {p p' p'' : Pad I} {R R' R'' : Frame I}

structure Frame.Refines (R R' : Frame I) : Prop where
  contains : R.vertices ⊆ R'.vertices
  accepts : ∀ {χ}, R'.allow χ → R.allow χ

theorem Frame.Refines.refl (R : Frame I) : R.Refines R := ⟨Subset.rfl,fun a => a⟩

theorem Frame.Refines.trans (a : R.Refines R') (b : R'.Refines R'') : R.Refines R'' :=
  ⟨a.contains.trans b.contains,fun h => a.accepts (b.accepts h)⟩

def Frame.Admits (R : Frame I) (φ : I → I) :=
  ∀ χ, R.allow χ → Coarse R.vertices φ χ

structure Mask (R : Frame I) (p : Pad I) (a : ℕ) (U : Finset I) : Prop where
  valid : a < p.next
  sub : U ⊆ R.vertices
  part : p.image a ⊆ U
  accurate : ∀ χ, R.allow χ → (p.image a).image χ = U.image χ

namespace Mask

theorem grow (a : Mask R p n U) (g : p.Ext p') : Mask R p' n U :=
  ⟨a.valid.trans_le g.len,a.sub,by rw [g.keeps a.valid];exact a.part,
    fun χ h => by rw [g.keeps a.valid];exact a.accurate χ h⟩

theorem later (a : Mask R p n U) (s : R.Refines R') : Mask R' p n U :=
  ⟨a.valid,a.sub.trans s.contains,a.part,fun χ h => a.accurate χ (s.accepts h)⟩

theorem zero (R : Frame I) (p : Pad I) : Mask R p 0 ∅ :=
  ⟨p.pos,empty_subset _,by rw [Pad.image,p.zero],
    fun _ _ => by rw [Pad.image,p.zero]⟩

theorem close (a : Mask R p n U) (h : R.Admits ψ) :
    Mask R p n (cluster R.vertices ψ U) :=
  ⟨a.valid,cluster_sub,a.part.trans (clustered a.sub),
    fun χ e => (a.accurate χ e).trans (projected (h χ e) a.sub)⟩

theorem expand (a : Mask R p n U) (h : R.allow χ) :
    SameClass χ (p.image n) ↔ SameClass χ U :=
  same_image (a.accurate _ h)

end Mask

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Wire
