import GMP.Panels.BagAdvance

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}


/-- The binary symmetric matrix of the original completed basis,
before all dummy-pair insertions. -/
noncomputable def K0 (_h : FrozenChart G s t k a) : Matrix (Node n m) (Node n m) Bit :=
  .of (Physical.bit (Change.baseAt G s))

def original (_h : FrozenChart G s t k a) (Q : UMP.Selection m) : Finset (Node n m) :=
  (Q.image (fun i => .inl (i,false))) ∪ (Q.image (fun i => .inl (i,true)))

/-- A probe has zero ordinary signal at a private entrance. -/
noncomputable def ordinarySignal : h.Terminal → SignalSpace n m
  | none => 0
  | some p => if h.future p then 0 else h.ports.vector (h.projectPlug p)

noncomputable def stencil (z : h.Terminal) : SignalSpace n m :=
  h.coefficients (h.ordinarySignal z)

noncomputable def polarity : h.Terminal → Bool
  | none => false
  | some p => decide (Layout.color h.tipColor p = 1)

namespace Bag

variable {h} (B : h.Bag)

noncomputable def U := h.original B.proposal ∪ h.singles B.spent
noncomputable def K : Matrix ↥B.U ↥B.U Bit := h.K0.submatrix Subtype.val Subtype.val

noncomputable def localPositions (J : h.Peak) :=
  h.original (B.proposal ∩ h.pairs J.val)

noncomputable def following (J : h.Peak) (p : ℕ) (x : Node n m) : Bit :=
  if busy : 0 < B.count (.inl J) then
    if p = B.count (.inl J) ∧ x ∈ B.localPositions J then
      h.pathMark x (B.anchor J busy)
    else 0
  else 0

noncomputable def offset : h.Terminal → SignalSpace n m
  | some (.inl (.inl J,p,_)) => B.following J p
  | some (.inr (.inl (.inl J,p,C))) => fun x =>
    if x ∈ B.localPositions J then ∑ i, h.stencil (h.outlet (.inl J) (p+1) C) i * h.K0 i x
    else 0
  | _ => 0

noncomputable def vector (z : h.Terminal) (x : ↥B.U) : Bit :=
  (∑ i, h.stencil z i * h.K0 i x.val) + B.offset z x.val

/-- Both virtual and realized versions are eligible probes. -/
inductive Unused : h.Terminal → Prop where
  | source (z : Fin n) (free : z ∈ B.free) : Unused (h.supply z)
  | enter (g : h.Group) (j : ℕ) (issued : h.present g j)
      (new : B.count g < j) : Unused (h.inlet g j)
  | leave (d : h.Draft) (b : Bool) (new : B.count d.group < d.step) :
      Unused (h.outlet d.group d.step (h.encoding d.group d.key b))

end Bag
end GMP.Panels.FrozenChart
