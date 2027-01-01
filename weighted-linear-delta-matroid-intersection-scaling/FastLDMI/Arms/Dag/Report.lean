import FastLDMI.Arms.Dag.Probe

/-! # Correctness for a probe of the original positions -/
open Finset
namespace FastLDMI.Arms.Dag

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {s t w r A L J R : Finset I} {i j k a b c : I} {φ ψ : I → I}
    {M : I → Symbol I K} {ρ : I → K} {P Q : Script I K}

theorem Report.merge (p : Paint (view M ρ) A L φ) (n : i ∈ A) (m : j ∈ A)
    (o : Output M A φ ρ L (color A φ (φ i)) (φ i) (M (φ i))
      (color A φ (φ j)) (φ j) J w k P) :
    Report M A L φ i j J (repaint φ w k) (restoreBoth M A φ i j P) ρ := by
  have l := p.root (p.fixed _ n)
  have r := p.root (p.fixed _ m)
  have y := o.reports.rev.lift p.upper r.toClan p.sub
    (x := M j) (p.entry _ m) (p.active _ m)
  refine ⟨y.rev.lift p.upper l.toClan p.sub (p.entry _ n) (p.active _ n),?_⟩
  intro e
  obtain ⟨d,b,g⟩ := o.silence e
  refine ⟨d,(p.trim d.sub b).recolor g.root,fun t u z => ?_⟩
  exact g.root.toClan.impossible p.upper
    (g.first.follow ((p.entry _ n).sub (sdiff_subset_sdiff d.sub g.left)))
    (g.second.follow ((p.entry _ m).sub (sdiff_subset_sdiff d.sub g.right)))
    (z.live p.upper d u) z

theorem Probe.report (q : Probe M A L φ i j J ψ P)
    (p : Paint (view M ρ) A L φ) (d : Fade (view M ρ) univ L) :
    Report M A L φ i j J ψ P ρ := by
  cases q with
  | gone n =>
    refine Report.empty p (fun _ _ z => ?_)
    exact n.elim (fun u => z.nonzero p.upper (d.gone i (mem_univ _) u))
      (fun u => z.rev.nonzero p.upper (d.gone j (mem_univ _) u))
  | none k l n m =>
    refine Report.empty p (fun _ _ z => ?_)
    obtain ⟨u,_,_,e,r⟩ := z.solve p.upper 0 1 0
    by_cases y : (view M ρ j).e = 0
    · exact z.rev.nonzero p.upper
        (Col.ext (p.special _ l m).1 y (funext (p.special _ l m).2))
    rw [(p.special _ l m).eval] at r
    rw [(p.special _ k n).eval,(mul_eq_zero.mp r).resolve_right y,zero_mul] at e
    exact zero_ne_one e
  | left k n m => exact Report.left p k n m
  | right k n m => exact (Report.left p k n m).rev
  | same n m h =>
    refine Report.empty p (fun _ y z => ?_)
    have v := p.entry _ n
    rw [h] at v
    exact (p.root (p.fixed _ m)).toClan.impossible p.upper v (p.entry _ m) y z
  | merge n m y v e =>
    exact Report.merge p n m (v.restore p (p.root (p.fixed _ n))
      (p.root (p.fixed _ m)) (color_apart A y) (e.safe ρ))

end FastLDMI.Arms.Dag
