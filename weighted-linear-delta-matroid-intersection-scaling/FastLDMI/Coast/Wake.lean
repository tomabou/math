import FastLDMI.Coast.Input

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Coast
open Arms Polar Port Gale
open Arms.Portal
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d z H : Finset V}
    {f g a b x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}


structure Real (h : V → V) (s t : Finset V) : Prop where
  sub : t ⊆ s
  legal : Shape h t
  nonempty : t.Nonempty

theorem Real.broken (w : Real h s t) (c : Calm h B s) : Broken B t :=
  c.broken w.sub w.legal w.nonempty

omit [Fintype V] in
theorem combine (v : Whole h t) (e : Disjoint s t) (n : d ⊆ s)
    (w : Shape h d) (u : z ⊆ t) (m : Shape h z) : Shape h (d ∪ z) :=
  w.join m (fun i a j b r => disjoint_left.mp e (n a) (v _ (u b) _ r))

theorem Lane.connect (l : Lane h q B s P t) (c : Calm h B s)
    (a b : V → K) (m : Real h t u) (v : Twin B u x y) :
    Dawn q B s t u a b ↔ ((start a b).process q B P).det x y ≠ 0 := by
  induction P using List.reverseRecOn generalizing t u x y with
  | nil =>
    obtain rfl := l.journey.last
    rw [Dawn.refl]
    exact (v.rep a b).trans (by rw [← start_det];rfl)
  | append_singleton L X ih =>
    obtain ⟨_,r,e⟩ := l.split
    obtain ⟨_,o,rfl,k,j⟩ := e.journey.step
    obtain rfl := j.last
    have d := c.restrict r.sub (r.journey.whole c.whole)
    have r₁ := d.restrict subset_union_left o.whole
    have r₂ := dark_tail d o.whole k.disjoint
    have z := e.member (.head _)
    have p : Real h (X.zone ∪ _) u :=
      ⟨m.sub.trans subset_union_right,m.legal,m.nonempty⟩
    rw [Dawn.step r.sub k.disjoint (z.whole.mp o.whole),process_snoc,advance_ne,ih r p v]
    refine or_congr_right <| exists_congr fun w => and_congr_right fun g => ?_
    exact ih r ⟨union_subset_union g.sub m.sub,
      combine r₂.whole k.disjoint g.sub ((z.sub g.sub).shape.mpr g.whole) m.sub m.legal,
      g.nonempty.mono subset_union_left⟩
      (v.prepend (k.restrict g.sub m.sub) (g.broken (z.clean r₁)) (m.broken r₂))

def Later (h : V → V) (B : Matrix V V K) (A : Site V K) (g : V → K) (t : Finset V) :=
  ∀ u, Real h A.zone u → ¬Disjoint u t → ¬KernelTest B u A.normal g

theorem Later.cut (z : Later h B A g u) (c : Calm h B A.zone)
    (l : Lane h q B A.zone P s) (j : Real h s t) (v : Twin B t x y) (d : ¬Disjoint t u) :
    ((start A.normal g).process q B P).det x y = 0 := by
  by_contra n
  obtain ⟨w,f,e,k⟩ := (l.connect c A.normal g j v).mpr n
  exact z _ ⟨union_subset (f.trans sdiff_subset) (j.sub.trans l.sub),
    combine (l.journey.whole c.whole) sdiff_disjoint f ((l.mirror.sub f).shape.mpr e)
      j.sub j.legal,j.nonempty.mono subset_union_right⟩
    (fun p => d (p.mono_left subset_union_right)) k

theorem Lane.prefix (l : Lane h q B s P t) (v : d ⊆ s \ t)
    (m : Whole q d) : Shape h d := (l.mirror.sub v).shape.mpr m


end
end FastLDMI.Coast
