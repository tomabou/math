import FastLDMI.Arms.Dag.Remove

/-! # The first branch uses the latest ordinary position. After its
failure the second branch compares against the enlarged color. -/
open Finset
namespace FastLDMI.Arms.Dag

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {s t w r A L J R g h : Finset I} {i j k a b c a' : I} {φ : I → I}
    {M : I → Symbol I K} {x y z : Symbol I K} {ρ : I → K}
    {P Q : Script I K}

omit [Fintype I] in
theorem Last.trim {x y : Col I K} (l : Last L x y k) (n : J ⊆ L) (v : k ∈ J) :
    Last J x y k := ⟨v,l.2.1,fun _ m => l.2.2 _ (n m)⟩

theorem Safe.pair (l : Last L ((x.mask t).atRow 0) (view M 0 j) k)
    (y : (M j).r k = 0) (n : k ∈ A)
    (d : Arrange (color A φ (φ k)) (φ k) t j g a h b)
    (u : Safe M A φ ρ L g a (M a) h b R w c P)
    (v : Safe M A φ ρ R s i x w c J r a' Q) :
    Safe M A φ ρ L s i x t j J r a' (.fork (firstPart M A φ k P) (.lift w (M j) Q)) := by
  intro m
  have p := m.paint.root (m.paint.fixed _ n)
  have o := d.restore m.paint p m.early (m.first_away l n) u
  have z := Sharp.lift (x := M k) m.paint.upper p.toClan m.paint.sub
    (m.paint.entry _ n) (m.paint.active _ n) o.reports
  have q := Sharp.pick (x := x.mask t) m.paint.upper l
    (l.2.1.resolve_right (not_not.mpr y)) y z
  have second (e : P.Silent ρ) := v ((m.trim (o.silence e).1.sub (o.silence e).2.1).after_zero
    (l.trim (o.silence e).1.sub ((o.silence e).2.1 n)) n (o.silence e).2.2)
  refine ⟨(q.unmask m.paint.upper m.early.toClan).both ?_,?_⟩
  · intro e
    obtain ⟨f,j₁,g⟩ := o.silence e
    have pass := Sharp.lift (x := M j) m.paint.upper g.root.toClan j₁
      g.second m.early.reach (second e).reports.rev
    exact pass.rev.restore m.paint.upper f
  intro e
  obtain ⟨f,j₁,g⟩ := o.silence e.1
  obtain ⟨f',j₂,g'⟩ := (second e.1).silence e.2
  have n₁ := f.trans f'
  exact ⟨n₁,j₂,(m.trim n₁.sub j₂).finish_zero (l.trim n₁.sub (j₂ n)) n
    (g.trim f'.sub) g'⟩

end FastLDMI.Arms.Dag
