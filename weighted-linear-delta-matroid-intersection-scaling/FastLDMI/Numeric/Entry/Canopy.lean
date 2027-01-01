import FastLDMI.Numeric.Entry.Layout
import FastLDMI.Numeric.Entry.Pullback

/-!
# Direct branch expansion from a table of effective contacts

The branch rows are materialized in a single block matrix. The high
pointer is sited at the upper end and the multiplier for its defining
equation at the lower end. The old pair coordinates are still in their
signed orientation at this stage.
-/

open Finset LDMI Sum
open scoped symmDiff

namespace FastLDMI.Numeric.Entry.Canopy

variable {V I K : Type} {P : Canopy V I K}

def route : Axes (V ⊕ V) I → Cone.Slot V (I ⊕ I)
  | inl (inl h) => Cone.up h
  | inl (inr h) => Cone.low h
  | inr i => Cone.leaf i

def unpack : Cone.Slot V (I ⊕ I) → Axes (V ⊕ V) I
  | inl (inl h) => inl (inl h)
  | inl (inr i) => inr i
  | inr h => inl (inr h)

@[simp] theorem unpack_route (x : Axes (V ⊕ V) I) : unpack (route x) = x := by
  rcases x with (_|_)|_ <;> rfl

@[simp] theorem route_unpack (x : Cone.Slot V (I ⊕ I)) : route (unpack x) = x := by
  rcases x with (_|_)|_ <;> rfl

theorem loc (P : Canopy V I K) (x : Axes V I) :
    P.tree.place P.site (unpack (inl x)) = P.atHigh x := by
  rcases x with _|(_|_) <;> rfl

variable [DecidableEq V] [DecidableEq I] [Field K]

def expanded (P : Canopy V I K) : Mat (Axes (V ⊕ V) I) K :=
  fun x y => Cone.matrix P.contact P.coeff (route x) (route y)

theorem expanded_alt (h : Alt P.contact) : Alt P.expanded := by
  have e := Cone.alt h P.coeff
  exact ⟨fun _ => e.diag _,fun _ _ => e.skew _ _⟩

structure Local (P : Canopy V I K) : Prop where
  layout : Layout P.tree
  placed : ∀ i, P.site i ∈ P.tree.verts
  alt : Alt P.contact
  parity : ∀ x y, (P.q x + P.q y -
      (P.tree.metric (P.atHigh x) (P.atHigh y) : ℤ)) % 2 = 0
  join : ∀ x y, Edge P.contact x y →
    (P.tree.metric (P.atHigh x) (P.atHigh y) : ℤ) ≤ P.q x + P.q y
  add : ∀ h x, P.coeff h x ≠ 0 →
    (P.tree.metric (P.atHigh x) (P.tree.pos (inr h)) : ℤ) ≤ P.q x + P.lowPay h

namespace Local

variable (r : P.Local)
include r

theorem lower (j : V) (x : Axes V I) (nz : Cone.row P.coeff j x ≠ 0) :
    (P.tree.metric (P.atHigh x) (P.tree.pos (inr j)) : ℤ) ≤ P.q x + P.lowPay j := by
  by_cases eq : x = inl j
  · subst x
    rw [atHigh,r.layout.span,lowPay]
    omega
  exact r.add _ _ (fun z => nz (by simp [Cone.row,eq,z]))

theorem safe : Fits P.tree P.site P.expanded P.prices := by
  intro x y
  rw [← unpack_route x,← unpack_route y]
  generalize route x = i
  generalize route y = j
  change Cone.matrix P.contact P.coeff (route (unpack i)) (route (unpack j)) ≠ 0 → _
  rw [route_unpack,route_unpack]
  have q (i : Axes V I) : P.prices (unpack (inl i)) = P.q i := by cases i <;> rfl
  rcases i with i|k <;> rcases j with j|l
  · rw [loc,loc,q,q]
    exact r.join i j
  · rw [loc,q]
    intro e
    exact r.lower l i (neg_ne_zero.mp e)
  · rw [loc,q,Tree.metric_comm,add_comm]
    exact r.lower k j
  · exact fun e => (e rfl).elim

end Local

variable [Fintype V] [Fintype I]

omit [Field K] [Fintype I] in
theorem image (s : Finset I) :
    (axes (univ : Finset (V ⊕ V)) s).image route = Cone.chosen (s.disjSum s) := by
  ext i
  rw [mem_image]
  constructor
  · rintro ⟨((j|j)|(x|x)),h,rfl⟩ <;> simp_all [route,Cone.chosen,Cone.leaf,Cone.low,Cone.up]
  · intro h
    refine ⟨unpack i,?_,route_unpack i⟩
    rcases i with (j|(x|x))|j <;> simp_all [unpack,Cone.chosen]

theorem complete (a : Alt P.contact) {D : (I ⊕ I) → Axes V I → K}
    (lift : Cone.Lift P.coeff D) (s : Finset I) :
    Complete P.expanded s ↔ Reg (Cone.pull P.contact D) (s.disjSum s) := by
  have e : Reg (Cone.matrix P.contact P.coeff)
      ((axes (univ : Finset (V ⊕ V)) s).image route) ↔ Complete P.expanded s :=
    reg_image (Function.LeftInverse.injective unpack_route) (fun _ _ _ _ => rfl)
  rw [← e,image,Cone.regular a lift]

/-- The form of the exit information needed for switching. The linear
map D is a certificate only. The executable switch never multiplies by D. -/
structure ExitTable (P : Canopy V I K) (B : Finset I) (w : I → ℤ)
    (F : Finset I → Prop) : Prop extends P.Local where
  signed : pairSum P.q = change B w
  pullback : ∃ D, Cone.Lift P.coeff D ∧
    ∀ s : Finset I, Reg (Cone.pull P.contact D) (s.disjSum s) ↔ F (B ∆ s)

theorem ExitTable.realized {B : Finset I} {w : I → ℤ} {F : Finset I → Prop}
    (r : P.ExitTable B w F) : Realized P.tree P.site P.expanded P.prices B w F := by
  refine ⟨expanded_alt r.alt,r.layout.shape,r.placed,r.layout.odd,P.aligned r.layout r.parity,
    r.safe,r.signed,P.balance,?_⟩
  obtain ⟨D,lift,h⟩ := r.pullback
  exact fun s => (complete r.alt lift s).trans (h s)

end FastLDMI.Numeric.Entry.Canopy
