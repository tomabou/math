import GMP.Panels.PfMark

/-!
# The edge of a unique crossing

An edge is directed according to its basic side but is reported
as a pair with its inner endpoint first.
-/

namespace GMP.Panels.Pf

open GMP.Graphic GMP.Search.Physical UMP.HI UMP.HI.Config UMP.HI.Reverse UMP.Frozen Finset

variable {V : Type} [DecidableEq V] {t : State V Bit} {U W X Y : Finset V} {x y z : V}
  {base : V → Bool} {M N : Finset (V × V)} {e : V × V}

def joins (M : Finset (V × V)) (X Y : Finset V) : Finset (V × V) :=
  (X ×ˢ Y).filter (fun p => touch M p.1 p.2)

omit [DecidableEq V] in
theorem between (d : Disjoint X Y) (l : x ∈ X) (r : y ∈ Y) (m : touch M x y) :
    ∃ e ∈ M, Cross X e ∧ (e = (x,y) ∨ e = (y,x)) := by
  have no := disjoint_right.mp d r
  rcases m with h|h
  · exact ⟨_,h,fun c => no (c.mp l),.inl rfl⟩
  · exact ⟨_,h,fun c => no (c.mpr l),.inr rfl⟩

theorem decompose (h : OnSupport t (X ∪ Y) M) (m : e ∈ M) (c : Cross X e) :
    ∃ x ∈ X, ∃ y ∈ Y, e = (x,y) ∨ e = (y,x) := by
  obtain ⟨_,a,b⟩ := h.2 _ m
  by_cases l : e.1 ∈ X
  · exact ⟨_,l,_,(mem_union.mp b).resolve_left (fun r => c (iff_of_true l r)),.inl rfl⟩
  · have r : e.2 ∈ X := of_not_not (fun n => c (iff_of_false l n))
    exact ⟨_,r,_,(mem_union.mp a).resolve_left l,.inr rfl⟩

theorem crossing (one : boundary X M = 1) : ∃ e, M.filter (Cross X) = {e} :=
  card_eq_one.mp (by unfold boundary at one; omega)

theorem single (h : OnSupport t (X ∪ Y) M) (d : Disjoint X Y) (one : boundary X M = 1) :
    (joins M X Y).card = 1 := by
  obtain ⟨e,eq⟩ := crossing one
  obtain ⟨m,c⟩ := mem_filter.mp (show e ∈ M.filter (Cross X) by simp [eq])
  obtain ⟨u,l,v,r,o⟩ := decompose h m c
  apply card_eq_one.mpr
  refine ⟨(u,v),?_⟩
  ext ⟨x,y⟩
  simp only [joins,mem_filter,mem_product,mem_singleton]
  constructor
  · rintro ⟨⟨a,b⟩,t⟩
    obtain ⟨f,p,q,z⟩ := between d a b t
    have same : f = e := mem_singleton.mp (eq ▸ mem_filter.mpr ⟨p,q⟩)
    subst f
    have xv : x ≠ v := fun e => disjoint_left.mp d (e ▸ a) r
    have yu : y ≠ u := fun e => disjoint_left.mp d l (e ▸ b)
    rcases o with rfl|rfl <;> simp [Prod.mk.injEq,xv.symm,yu.symm] at z <;>
      first | exact Prod.ext z.1.symm z.2.symm | exact Prod.ext z.2.symm z.1.symm
  · rintro eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    refine ⟨⟨l,r⟩,?_⟩
    rcases o with rfl|rfl
    · exact .inl m
    · exact .inr m

theorem reduced (d : Disjoint X Y) (l : x ∈ X) (r : y ∈ Y) (m : touch M x y)
    (one : boundary X M = 1) (n : e ∈ M) (ne : e ≠ (x,y)) (nf : e ≠ (y,x)) :
    e.1 ∈ X ↔ e.2 ∈ X := by
  by_contra no
  obtain ⟨f,a,b,o⟩ := between d l r m
  have eq : e = f := card_le_one.mp
    (show (M.filter (Cross X)).card ≤ 1 by unfold boundary at one; omega)
    e (mem_filter.mpr ⟨n,no⟩) f (mem_filter.mpr ⟨a,b⟩)
  exact nf (eq.trans (o.resolve_left (fun h => ne (eq.trans h))))

end GMP.Panels.Pf
