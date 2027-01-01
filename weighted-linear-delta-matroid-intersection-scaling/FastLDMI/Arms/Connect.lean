import FastLDMI.Arms.Dawn

/-! # TF6. Nonzero formal determinant iff some earlier choices succeed -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms
open Portal Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s t u q : Finset V} {f g a b x y : V → K}
    {X A : Site V K} {L M P : List (Site V K)}

theorem Portal.advance_ne {p : Portal V K} :
    (p.advance h B X).det x y ≠ 0 ↔ p.det x y ≠ 0 ∨
      ∃ t, Packet h X.zone t ∧
        p.det (echo B t X.normal) (wedge (B X.pivot) x y) ≠ 0 := by
  simp only [Ne,advance_zero]
  simp only [not_and_or, not_forall, exists_prop]

theorem March.connect (q : March h B s P t) (c : Clean h B s)
    (a b : V → K) (m : Packet h t u) (v : Twin B u x y) :
    Dawn h B s t u a b ↔ ((start a b).process h B P).det x y ≠ 0 := by
  induction P using List.reverseRecOn generalizing t u x y with
  | nil =>
    obtain rfl := q.last
    rw [Dawn.refl]
    exact (v.rep a b).trans (by rw [← start_det];rfl)
  | append_singleton L X ih =>
    obtain ⟨_,l,r⟩ := q.split
    obtain ⟨_,o,rfl,k,j⟩ := r.step
    obtain rfl := j.last
    have d := c.restrict l.sub (l.whole c.whole)
    have r₁ := d.restrict subset_union_left o.whole
    have r₂ := k.clean o d
    have p : Packet h (X.zone ∪ _) u :=
      ⟨m.sub.trans subset_union_right,m.whole,m.nonempty⟩
    rw [Dawn.step l.sub k.disjoint o.whole,process_snoc,advance_ne,ih l p v]
    refine or_congr_right <| exists_congr fun w => and_congr_right fun e => ?_
    exact ih l ⟨union_subset_union e.sub m.sub,e.whole.join m.whole,
        e.nonempty.mono subset_union_left⟩
      (v.prepend (k.restrict e.sub m.sub) (e.broken r₁) (m.broken r₂))

end FastLDMI.Arms
