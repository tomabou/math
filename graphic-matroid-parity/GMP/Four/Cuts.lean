import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card

/-!
# Calculus of tree cuts

An edge is represented by a binary function on the vertices. Its
location when viewed from another edge can be taken to be either
endpoint. The one tree property we use is that a vertex cannot lie
on the far sides of two distinct edges as viewed from each other.
-/

namespace GMP.Four

variable {V E : Type} {x y z r s t : E} {u v w : V} {Q : V → Prop}

theorem xor_ne {a b c d : Bool} (h : a ≠ c) (k : b ≠ d) :
    (a ^^ b) = (c ^^ d) := by
  decide +revert

theorem xor_both {a b c d : Bool} (h : (a ^^ b) = (c ^^ d)) : a = c ↔ b = d := by
  decide +revert

theorem two {a b c : Bool} (h : a ≠ b) : c = a ∨ c = b := by
  decide +revert

theorem same {a b c : Bool} (h : a ≠ c) (k : b ≠ c) : a = b :=
  (two h).resolve_right k |>.symm

def Path (f : V → Bool) (u v : V) := f u ≠ f v

def Varies (f : V → Bool) (Q : V → Prop) := ∃ u, Q u ∧ ∃ v, Q v ∧ Path f u v

def Cross (Q : V → Prop) (f g : V → Bool) :=
  ∀ a b, ∃ v, Q v ∧ f v ≠ a ∧ g v ≠ b

theorem Cross.flip {f g : V → Bool} (p : Cross Q f g) : Cross Q g f := by
  intro a b
  obtain ⟨v,q,h,k⟩ := p b a
  exact ⟨v,q,k,h⟩

theorem Cross.varies {f g : V → Bool} (p : Cross Q f g) : Varies f Q := by
  obtain ⟨v,q,_,_⟩ := p false false
  obtain ⟨w,r,h,_⟩ := p (f v) false
  exact ⟨w,r,v,q,h⟩

structure Tree (V E : Type) where
  side : E → V → Bool
  loc : E → V
  compatible : ∀ {x y}, x ≠ y → ∀ v, side x v = side x (loc y) ∨ side y v = side y (loc x)

namespace Tree

variable {T : Tree V E}

def Uses (T : Tree V E) (u v : V) (x : E) := Path (T.side x) u v
def Separates (T : Tree V E) (x y z : E) := T.Uses (T.loc y) (T.loc z) x
def Inside (T : Tree V E) (Q : V → Prop) (x : E) := Varies (T.side x) Q

theorem Uses.symm (p : T.Uses u v x) : T.Uses v u x := Ne.symm p

theorem Separates.symm (p : T.Separates x y z) : T.Separates x z y := Uses.symm p

theorem far (ne : x ≠ y) (p : T.Uses u (T.loc y) x) : T.side y u = T.side y (T.loc x) :=
  (T.compatible ne u).resolve_left p

theorem forward (ne : x ≠ y) (p : T.Separates x y z) :
    T.side y (T.loc z) = T.side y (T.loc x) :=
  far ne (Uses.symm p)

theorem Uses.through (a : T.Uses u v x) (b : T.Uses u v z)
    (yx : y ≠ x) (yz : y ≠ z) (between : T.Separates y x z) :
    T.Uses u v y := by
  intro eq
  have q (i : E) (hi : y ≠ i) (h : T.Uses u v i) : T.side y (T.loc i) = T.side y u := by
    by_contra bad
    exact h ((far hi (Ne.symm bad)).trans (far hi (show T.Uses v (T.loc i) y from
      fun k => bad (eq.trans k).symm)).symm)
  exact between ((q _ yx a).trans (q _ yz b).symm)

theorem Inside.between (a : T.Inside Q x) (b : T.Inside Q z)
    (yx : y ≠ x) (yz : y ≠ z) (p : T.Separates y x z) : T.Inside Q y := by
  have away (i : E) (hi : y ≠ i) (h : T.Inside Q i) :
      ∃ u, Q u ∧ T.side y u = T.side y (T.loc i) := by
    obtain ⟨u,l,v,r,f⟩ := h
    by_cases e : T.side y u = T.side y (T.loc i)
    · exact ⟨u,l,e⟩
    refine ⟨v,r,?_⟩
    by_contra k
    exact f ((far hi e).trans (far hi k).symm)
  obtain ⟨u,l,eq⟩ := away _ yx a
  obtain ⟨v,r,eq'⟩ := away _ yz b
  exact ⟨u,l,v,r,fun e => p (eq.symm.trans (e.trans eq'))⟩

end Tree
end GMP.Four
