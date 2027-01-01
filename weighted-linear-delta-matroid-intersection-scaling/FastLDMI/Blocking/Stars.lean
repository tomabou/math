import FastLDMI.Blocking.Wires

/-!
Build all the required active components. Each column is scanned once
at the wire it selected. That one scan connects its entire support,
and every other wire touching the column already has one endpoint in
the connected support.
-/

namespace FastLDMI.Blocking.Forest
open Sparse Root

variable {X I W K : Type} [Field K] {B : I → X → K} {A : I → Prop}
    {L : List (Branch X W)} {S : List (Note X I W)} {C : Columns X I}
    {H : List (Wire X I W)} {z : Panel X I W}
    {w : Wire X I W} {x y : X} {i j : I}

def Anchor (w : Wire X I W) (i : I) := i = w.1.1 ∨ i = w.1.2

theorem Pointed.endpoint (h : Pointed B L w) (hx : Touch w x) :
    ∃ i, Anchor w i ∧ B i x ≠ 0 := by
  have nz : B w.1.1 x ≠ 0 ∨ B w.1.2 x ≠ 0 := by
    rcases hx with rfl|rfl
    · exact minor_col h.2
    exact minor_col (minor_swap h.2)
  exact nz.elim (fun e => ⟨_,.inl rfl,e⟩) (fun e => ⟨_,.inr rfl,e⟩)

theorem CoreWire.active (h : CoreWire S w) (k : Labelled A B L S) (hi : Anchor w i) :
    A i := by
  obtain ⟨a,b,_⟩ := k.core h
  rcases hi with rfl|rfl <;> assumption

theorem CoreWire.path (h : CoreWire S w) (k : Labelled A B L S)
    (hw : w ∈ H) (hi : Anchor w i) (hj : Anchor w j) : Chain A (arcs H) i j := by
  have a := h.active k hi
  have b := h.active k hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · exact .here a
  · exact .step a b ⟨w,hw,.inl rfl⟩
  · exact .step a b ⟨w,hw,.inr rfl⟩
  exact .here a

variable [DecidableEq K]

def endpoint (B : I → X → K) (w : Wire X I W) (i : I) :=
  if minor B i w.1.1 w.2.1.1 w.2.1.2 = 0 then w.1.2 else w.1.1

def star (B : I → X → K) (w : Wire X I W) (i : I) : Wire X I W :=
  ((i,endpoint B w i),w.2)

theorem endpoint_on (B : I → X → K) (w : Wire X I W) (i : I) : Anchor w (endpoint B w i) := by
  unfold endpoint; split
  · exact .inr rfl
  exact .inl rfl

theorem Pointed.star (h : Pointed B L w) (hx : Touch w x) (nz : B i x ≠ 0) :
    Pointed B L (Forest.star B w i) := by
  have b : pairAt B w.2.1.1 w.2.1.2 i ≠ 0 := by
    intro e
    rcases hx with rfl|rfl
    · exact nz (congrArg Prod.fst e)
    exact nz (congrArg Prod.snd e)
  refine ⟨h.1,?_⟩
  change minor B i (Forest.endpoint B w i) w.2.1.1 w.2.1.2 ≠ 0
  unfold Forest.endpoint
  split
  · rename_i z
    exact (cross_split h.2 b).resolve_left (fun e => cross_swap e z)
  assumption

structure Spread (B : I → X → K) (C : Columns X I) (z : Panel X I W)
    (H : List (Wire X I W)) : Prop where
  init : z.1 ⊆ H
  arms : ∀ x w, z.2 x = some w → ∀ i ∈ (C x).2, star B w i ∈ H

theorem Spread.column (h : Spread B C z H) (b : Indexed A B C)
    (k : Labelled A B L S) (c : Complete S z)
    (w : Wire X I W) (e : CoreWire S w) (hx : Touch w x)
    (hi : A i) (ai : B i x ≠ 0) (hj : A j) (aj : B j x ≠ 0) :
    Chain A (arcs H) i j := by
  obtain ⟨u,a⟩ := c.hit _ e x hx
  have p := (c.valid _ _ a).2
  have hu := h.init ((c.listed _).mpr p)
  have path (v) (hv : A v) (av : B v x ≠ 0) : Chain A (arcs H) v (endpoint B u v) :=
    .step hv (p.active k (endpoint_on ..))
      ⟨_,h.arms x u a _ ((b.mem v x).mpr ⟨hv,av⟩),.inl rfl⟩
  exact .join (path i hi ai) (.join (p.path k hu (endpoint_on ..) (endpoint_on ..))
    (.rev (path j hj aj)))

theorem Spread.joint (h : Spread B C z H) (b : Indexed A B C)
    (k : Labelled A B L S) (c : Complete S z)
    (w : Wire X I W) (e : CoreWire S w) (hx : Touch w x)
    (hi : A i) (ai : B i x ≠ 0) : Chain A (arcs H) i w.1.1 := by
  have u := h.init ((c.listed _).mpr e)
  have pw := (k.core e).2.2
  obtain ⟨j,hj,nz⟩ := pw.endpoint hx
  exact .join (h.column b k c w e hx hi ai (e.active k hj) nz) (e.path k u hj (.inl rfl))

theorem Spread.active (h : Spread B C z H) (b : Indexed A B C)
    (k : Labelled A B L S) (c : Complete S z) (r : plies B (arcs L) i j)
    (hi : A i) (hj : A j) : Chain A (arcs H) i j := by
  rw [← k.graph] at r
  obtain ⟨x,y,⟨e,he,s⟩,d⟩ := r
  have m : minor B i j e.1.1 e.1.2 ≠ 0 := by
    rcases s with a|a
    · rw [a]; exact d
    rw [a]; exact minor_swap d
  obtain ⟨u,v,eq⟩ := (k.basis _ he).active hi hj m
  let w : Wire X I W := ((u,v),original e)
  have eqw : CoreWire S w := ⟨e,he,eq,rfl⟩
  have reach (a) (ha : A a) (ea : B a e.1.1 ≠ 0 ∨ B a e.1.2 ≠ 0) :
      Chain A (arcs H) a w.1.1 := by
    rcases ea with ea|ea
    · exact h.joint b k c w eqw (.inl rfl) ha ea
    exact h.joint b k c w eqw (.inr rfl) ha ea
  rw [minor_transpose] at m
  exact .join (reach i hi (minor_col m)) (.rev (reach j hj (minor_col (minor_swap m))))

end FastLDMI.Blocking.Forest
