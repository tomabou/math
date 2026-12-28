import GMP.Time.Search.OrbitPaid

/-!
# Charging the concrete pulse and turn loops to the union tree
-/

namespace GMP.Search.Orbit

open Mini

open Mini.Local

variable {b c : System} {p q : Line} {R I S : Rel} {i j t : ℕ}

namespace Paid

variable {s u : Phase} {l : List Signal}

theorem issue (a : Paid b s.equiv s.issued) (f : s.reciprocal b i j) :
    Paid b s.equiv (stampR s.issued i j) := by
  obtain ⟨p,z⟩ := a
  have current : ∀ x y, eligible b p p.last x y ↔ s.pending b x y := by
    intro x y
    unfold eligible Phase.pending subR
    rw [z.current]
    exact ⟨fun q => ⟨q.1,q.2.2.2⟩,fun q =>
      ⟨q.1,(z.awake _).mpr (.inl q.1.1),(z.awake _).mpr (.inr q.1.2.1),q.2⟩⟩
  have edge := f.1.1.1
  have e := (current i j).mpr f.1.1
  refine ⟨p,z.good,z.current,z.awake,z.sorted,?_⟩
  rintro x y (h|⟨rfl,rfl⟩)
  · exact z.history _ _ h
  refine ⟨_,le_rfl,⟨e,?_⟩,e,?_⟩
  · intro w hw v m
    exact f.1.2 _ hw ((current _ _).mp v) ((System.lowOrder v.1 edge).mpr m)
  intro w hw v m
  exact f.2.2 _ hw ((current _ _).mp v) ((System.highOrder v.1 edge).mpr m)

theorem history (a : Paid b s.equiv s.issued) (h : Phase.History b s l u) :
    Paid b u.equiv u.issued := by
  induction h with
  | halt => exact a
  | next act _ ih =>
    apply ih
    cases act with
    | issue _ _ f => exact a.issue f.1
    | merge _ _ _ f =>
      have e := f.1.1.1.1
      exact a.merge (.inl e.1) (.inr e.2.1)

theorem turn {x y : Turn.State} (a : Paid c x.work I) (h : Turn.History b x l y)
    (sub : Included b.edges c.edges) : Paid c y.work I := by
  induction h with
  | halt => exact a
  | next act _ ih =>
    cases act with
    | merge _ _ f _ =>
      have e := sub _ _ f.1.1.1
      exact ih (a.merge (.inl e.1) (.inr e.2.1))

end Paid

end GMP.Search.Orbit

