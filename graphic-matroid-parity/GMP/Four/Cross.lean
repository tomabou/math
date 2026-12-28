import GMP.Four.Support

/-!
# When two positions give crossing splits

Restrict attention to edges separating the terminals. If neither
support separates any two of the other's edges, choose its test
value at an arbitrary edge of the other support. An opposite value
requires a far side. A terminal opposite both values would lie on
two incompatible far sides.

The proof works for an arbitrary terminal set, including terminals
at internal vertices of the minimal spanning subtree.
-/

namespace GMP.Four

variable {V E : Type} {x y z r s t : E} {u v w : V} {Q : V → Prop}
variable {T : Tree V E}

namespace Support

variable {A B : Support E}

theorem reference (A : Support E) (T : Tree V E) (Q : V → Prop) (y : E) :
    ∃ b, ∀ u, Q u → A.bit T u ≠ b →
      ∃ x ∈ A, T.Inside Q x ∧ T.Uses u (T.loc y) x := by
  by_cases p : ∀ u, Q u → ∃ x ∈ A, T.Inside Q x ∧ T.Uses u (T.loc y) x
  · exact ⟨false,fun u h _ => p u h⟩
  push Not at p
  obtain ⟨v,h,k⟩ := p
  refine ⟨A.bit T v,?_⟩
  intro u hu ne
  obtain ⟨x,hx,use⟩ := On.exists ne
  have a : T.Inside Q x := ⟨u,hu,v,h,use⟩
  have eq : T.side x v = T.side x (T.loc y) := not_ne_iff.mp (k x hx a)
  exact ⟨x,hx,a,fun e => use (e.trans eq.symm)⟩

def Straddles (A B : Support E) (T : Tree V E) (Q : V → Prop) :=
  ∃ x ∈ A, T.Inside Q x ∧ ∃ y z, B.Duo y z ∧
    T.Inside Q y ∧ T.Inside Q z ∧ T.Separates x y z

theorem aligned (p : ¬ Straddles A B T Q) (xA : x ∈ A) (yB : y ∈ B) (zB : z ∈ B)
    (ix : T.Inside Q x) (iy : T.Inside Q y) (iz : T.Inside Q z) :
    T.side x (T.loc y) = T.side x (T.loc z) := by
  by_contra h
  have ne : y ≠ z := fun eq => h (congrArg (T.side x ∘ T.loc) eq)
  exact p ⟨x,xA,ix,y,z,⟨yB,zB,ne⟩,iy,iz,h⟩

theorem straddles_or (p : A.Disjoint B) (h : Cross Q (A.bit T) (B.bit T)) :
    Straddles A B T Q ∨ Straddles B A T Q := by
  obtain ⟨x,xA,ix⟩ := varies h.varies
  obtain ⟨y,yB,iy⟩ := varies h.flip.varies
  obtain ⟨a,ha⟩ := reference A T Q y
  obtain ⟨b,hb⟩ := reference B T Q x
  obtain ⟨u,qu,ne,ne'⟩ := h a b
  obtain ⟨r,rA,ir,ur⟩ := ha u qu ne
  obtain ⟨s,sB,is,us⟩ := hb u qu ne'
  by_contra! bad
  rcases T.compatible (p _ rA _ sB) u with e|e
  · exact ur (e.trans (aligned bad.1 rA sB yB ir is iy))
  · exact us (e.trans (aligned bad.2 sB rA xA is ir ix))

theorem Straddles.exposed (p : A.Disjoint B) (h : Cross Q (A.bit T) (B.bit T))
    (a : Straddles A B T Q) :
    ∃ y z, B.Duo y z ∧ T.Inside Q y ∧ T.Inside Q z ∧ A.On T (T.loc y) (T.loc z) := by
  obtain ⟨x,xA,_,y,z,d,iy,iz,s⟩ := a
  refine ⟨y,z,d,iy,iz,?_⟩
  intro eq
  obtain ⟨u,_,ne,ne'⟩ := h (A.bit T (T.loc y)) (B.bit T (T.loc x))
  obtain ⟨r,rB,rp⟩ := On.exists ne'
  have same (i) (hi : i ∈ A) : T.side r (T.loc i) = T.side r (T.loc x) := by
    by_cases e : i = x
    · rw [e]
    have ad : A.Duo x i := ⟨xA,hi,Ne.symm e⟩
    have f := eq
    rw [ad.bit,ad.bit] at f
    have g : T.Separates i y z := fun k => s ((xor_both f).mpr k)
    rcases d.all rB with rfl|rfl
    · exact (Tree.forward (p _ hi _ d.1) g).symm.trans (Tree.forward (p _ xA _ d.1) s)
    · exact (Tree.forward (p _ hi _ d.2.1) g.symm).symm.trans
        (Tree.forward (p _ xA _ d.2.1) s.symm)
  have atR : A.bit T u = A.bit T (T.loc r) := by
    by_contra bad
    obtain ⟨i,hi,ip⟩ := On.exists bad
    exact rp ((Tree.far (p _ hi _ rB) ip).trans (same i hi))
  rcases d.all rB with rfl|rfl
  · exact ne atR
  · exact ne (atR.trans eq.symm)

end Support
end GMP.Four
