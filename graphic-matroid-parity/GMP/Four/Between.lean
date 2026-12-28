import GMP.Four.Cross

/-!
# Detecting a segment between two used edges

All betweenness assertions are about an individual fundamental
cut. No separate representation of a path is needed.
-/

namespace GMP.Four

variable {V E : Type} {x y z r s t : E} {u v w : V} {Q : V → Prop}
variable {T : Tree V E}

namespace Tree

/-- A fourth edge that lies on the path and does not separate
    the outer pair must extend it on one of the two sides. -/
theorem extend (p : T.Uses u v z) (q : T.Uses u v r) (q' : T.Uses u v s)
    (xr : x ≠ r) (xs : x ≠ s) (zr : z ≠ r) (zs : z ≠ s)
    (mid : T.Separates x r s) (out : T.side z (T.loc r) = T.side z (T.loc s)) :
    T.Separates r x z ∨ T.Separates s x z := by
  have away {u v : V} (e : T.Uses u (T.loc r) z) (a : T.Uses u v r) (b : T.Uses u v s)
      (hr : T.side r (T.loc x) = T.side r (T.loc z))
      (hs : T.side s (T.loc x) = T.side s (T.loc z)) : False := by
    have ur : T.side r u = T.side r (T.loc x) := (far zr e).trans hr.symm
    have us : T.side s u = T.side s (T.loc x) :=
      (far zs (show T.Uses u (T.loc s) z from fun h => e (h.trans out.symm))).trans hs.symm
    have vr : T.Uses v (T.loc x) r := fun h => a (ur.trans h.symm)
    have vs : T.Uses v (T.loc x) s := fun h => b (us.trans h.symm)
    exact mid ((far xr.symm vr).symm.trans (far xs.symm vs))
  unfold Separates Uses Path at *
  by_contra! bad
  by_cases h : T.side z u = T.side z (T.loc r)
  · exact away (fun e => p (h.trans e.symm)) q.symm q'.symm bad.1 bad.2
  exact away h q q' bad.1 bad.2

end Tree

namespace Support

variable {A B : Support E}

/-- If a cut is the same at two vertices but not at a path edge
    then the support consists of two edges bracketing the given one. -/
theorem bracket (p : T.Uses u v x) (avoid : x ∉ A)
    (eq : A.bit T u = A.bit T v) (bad : A.On T u (T.loc x)) :
    ∃ r s, A.Duo r s ∧ T.Uses u v r ∧ T.Uses u v s ∧ T.Separates x r s := by
  obtain ⟨r,rA,u'⟩ := bad.exists
  obtain ⟨s,sA,v'⟩ := On.exists (show A.On T v (T.loc x) from fun k => bad (eq.trans k))
  have ur := Tree.far (show r ≠ x from fun h => avoid (h ▸ rA)) u'
  have vs := Tree.far (show s ≠ x from fun h => avoid (h ▸ sA)) v'
  have mid : T.Separates x r s := fun h => p (ur.trans (h.trans vs.symm))
  have ne : r ≠ s := fun h => mid (congrArg (T.side x ∘ T.loc) h)
  refine ⟨r,s,⟨rA,sA,ne⟩,?_,?_,mid⟩
  · intro h
    have vr := Tree.far (show r ≠ x from fun j => avoid (j ▸ rA))
      (show T.Uses v (T.loc x) r from fun k => u' (h.trans k))
    exact p (ur.trans vr.symm)
  · intro h
    have us := Tree.far (show s ≠ x from fun j => avoid (j ▸ sA))
      (show T.Uses u (T.loc x) s from fun k => v' (h.symm.trans k))
    exact p (us.trans vs.symm)

def Across (A B : Support E) (T : Tree V E) (Q : V → Prop) :=
  ∃ r s, B.Duo r s ∧ T.Inside Q r ∧ T.Inside Q s ∧ A.On T (T.loc r) (T.loc s)

theorem crossing (p : A.Disjoint B) (h : Cross Q (A.bit T) (B.bit T)) :
    Across A B T Q ∨ Across B A T Q :=
  (straddles_or p h).imp (Straddles.exposed p h) (Straddles.exposed p.flip h.flip)

theorem across_pair (p : A.Disjoint B) (d : B.Duo r s)
    (a : A.On T (T.loc r) (T.loc s)) (ir : T.Inside Q r) (is : T.Inside Q s) :
    ∃ x ∈ A, T.Inside Q x ∧ T.Separates x r s := by
  obtain ⟨x,xA,mid⟩ := a.exists
  exact ⟨x,xA,ir.between is (p _ xA _ d.1) (p _ xA _ d.2.1) mid,mid⟩

end Support
end GMP.Four
