import FastLDMI.Arms.Dag.Duel

/-! # Semantics of the local cases of a comparison -/
open Finset
namespace FastLDMI.Arms.Dag

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {s t w r A L J g h : Finset I} {i j k a b c : I} {φ : I → I}
    {M : I → Symbol I K} {x y z : Symbol I K} {ρ : I → K}
    {P Q : Script I K}

structure Output (M : I → Symbol I K) (A : Finset I) (φ : I → I) (ρ : I → K)
    (L s : Finset I) (i : I) (x : Symbol I K) (t : Finset I) (j : I)
    (J w : Finset I) (b : I) (P : Script I K) : Prop where
  reports : Sharp M L x (M j) ρ P
  silence : P.Silent ρ →
    Fade (view M ρ) L J ∧ A ⊆ J ∧
    Joined (view M ρ) A J φ s i (x.atRow ρ) t j (view M ρ j) w b

abbrev Safe (M : I → Symbol I K) (A : Finset I) (φ : I → I) (ρ : I → K)
    (L s : Finset I) (i : I) (x : Symbol I K) (t : Finset I) (j : I)
    (J w : Finset I) (b : I) (P : Script I K) :=
  Matchup (view M ρ) A L φ s i (x.atRow ρ) t j →
    Output M A φ ρ L s i x t j J w b P

theorem Arrange.restore (l : Arrange s i t j g a h c)
    (p : Paint (view M ρ) A L φ)
    (u : Root (view M ρ) A L φ s i) (v : Root (view M ρ) A L φ t j)
    (d : Disjoint s t) (z : Safe M A φ ρ L g a (M a) h c J w b P) :
    Output M A φ ρ L s i (M i) t j J w b P := by
  cases l with
  | keep e => exact z ⟨p,u.toHold,v,d,e⟩
  | flip e =>
    have y := z ⟨p,v.toHold,u,d.symm,e.le⟩
    refine ⟨y.reports.rev,fun g => ?_⟩
    obtain ⟨q,n,r⟩ := y.silence g
    exact ⟨q,n,r.swap⟩

namespace Safe

theorem dark (a : ¬Ordinary A ((x.mask t).atRow 0))
    (v : Thin M A (x.mask t) (M j) L J P) :
    Safe M A φ ρ L s i x t j J (s ∪ t) j P := by
  intro m
  obtain ⟨z,r⟩ := v.sound m.paint.toBase a m.early.reach
  refine ⟨z.unmask m.paint.upper m.early.toClan,fun p => ?_⟩
  obtain ⟨d,g,e⟩ := r p
  exact ⟨d,g,(m.trim d.sub g).finish e.ratio⟩

theorem leaf (l : Quiet L ((x.mask t).atRow 0) (view M 0 j)) :
    Safe M A φ ρ L s i x t j L (s ∪ t) j (.say (x.minor (M j))) := by
  intro m
  have y := Sharp.base (x := x.mask t) (y := M j) m.paint.upper l
  refine ⟨y.unmask m.paint.upper m.early.toClan,fun p => ?_⟩
  change (x.minor (M j)).val ρ = 0 at p
  rw [Symbol.minor_val] at p
  exact ⟨.refl _ _,m.paint.sub,m.quiet l p⟩

theorem outside (n : ¬Ordinary A ((trial M x t j k).atRow 0))
    (v : Thin M A (trial M x t j k) (M j) L J P) :
    Safe M A φ ρ L s i x t j J (s ∪ t) j P := by
  intro m
  obtain ⟨z,r⟩ := v.sound m.paint.toBase n m.early.reach
  have l := Sharp.diff (x := x.mask t) k z.rev
  refine ⟨l.unmask m.paint.upper m.early.toClan,fun p => ?_⟩
  obtain ⟨d,g,e⟩ := r p
  exact ⟨d,g,(m.trim d.sub g).finish
    (Ratio.restore (i := k) e.ratio (Ratio.refl _ _))⟩

end Safe
end FastLDMI.Arms.Dag
