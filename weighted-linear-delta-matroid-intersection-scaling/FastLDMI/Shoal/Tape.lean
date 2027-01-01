import FastLDMI.Shoal.Port

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Shoal
open Arms Polar Port Gale Coast Star
open Arms.Portal
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d H : Finset V}
    {f g a b x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}

variable {l r : List V} {D E : List (Slot V K)}


theorem travel (m : Lane h q B s P t) (e : Tape q B P d D)
    (c : Calm h B s) (v : Coast.Real h t u) (w : Twin B u x y) :
    Coast.Real h s (d ∪ u) ∧ Twin B (d ∪ u) (turn D x y).1 (turn D x y).2 := by
  induction e generalizing s with
  | nil =>
    rw [m.journey.last,empty_union];exact ⟨v,w⟩
  | @skip P d D X _ ih =>
    obtain ⟨u,b,rfl,o,g⟩ := m.journey.step
    obtain ⟨z,n⟩ := ih ⟨g,m.mirror.sub (sdiff_subset_sdiff subset_union_right Subset.rfl)⟩
      (dark_tail c b.whole o.disjoint)
    exact ⟨⟨z.sub.trans subset_union_right,z.legal,z.nonempty⟩,n⟩
  | @pick P d D X a k _ ih =>
    obtain ⟨u,b,rfl,o,g⟩ := m.journey.step
    have l := dark_tail c b.whole o.disjoint
    obtain ⟨z,n⟩ := ih ⟨g,m.mirror.sub (sdiff_subset_sdiff subset_union_right Subset.rfl)⟩ l
    have j := m.member (.head _)
    rw [union_assoc]
    exact ⟨⟨union_subset_union k.sub z.sub,
      combine l.whole o.disjoint k.sub ((j.sub k.sub).shape.mpr k.whole) z.sub z.legal,
      k.nonempty.mono subset_union_left⟩,n.prepend (o.restrict k.sub z.sub)
        (k.broken (m.clean_site c (.head _))) (z.broken l)⟩

theorem pull (m : Lane h q B s P t) (c : Calm h B s) (z : Coast.Real h s u)
    (n : ¬ Disjoint u t) :
    Coast.Real h t (u ∩ t) ∧ ∃ D, Tape q B P (u \ t) D := by
  have v := m.journey.whole c.whole
  have k := z.legal.meet c.fix (c.whole.diff v)
  have a : u ∩ (s \ t) = u \ t := by rw [←inter_sdiff_assoc,inter_eq_left.mpr z.sub]
  rw [a] at k
  exact ⟨⟨inter_subset_right,z.legal.meet c.fix v,not_disjoint_iff_nonempty_inter.mp n⟩,
    Tape.covers m.march (sdiff_subset_sdiff z.sub Subset.rfl)
      ((m.mirror.sub (sdiff_subset_sdiff z.sub Subset.rfl)).shape.mp k)⟩

theorem readout (m : Lane h q B s P t) (e : Tape q B P d D)
    (c : Calm h B s) (v : Coast.Real h t u) (w : Twin B u x y) :
    KernelTest B (d ∪ u) f g ↔ value f g D x y ≠ 0 :=
  (travel m e c v w).2.rep _ _


end
end FastLDMI.Shoal
