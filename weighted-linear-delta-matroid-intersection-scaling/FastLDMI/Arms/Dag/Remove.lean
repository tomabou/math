import FastLDMI.Arms.Dag.Local

/-! # Test and retire a second-source-only latest position -/
open Finset
namespace FastLDMI.Arms.Dag.Safe

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {s t w r A L J g h : Finset I} {i j k a b c : I} {φ : I → I}
    {M : I → Symbol I K} {x y z : Symbol I K} {ρ : I → K}
    {P Q : Script I K}

theorem retire (n : k ∈ L \ A)
    (v : Safe M A φ ρ (L.erase k) s i x t j J w b P)
    (m : Matchup (view M ρ) A L φ s i (x.atRow ρ) t j)
    (l : Sharp M L x (M j) ρ (.add k (.lift A z (.say (M k).e)))) :
    Output M A φ ρ L s i x t j J w b (.fork (.add k (.lift A z (.say (M k).e))) P) := by
  have u (e : (M k).e.val ρ = 0) := m.paint.toBase.delete n e
  have y (e : (M k).e.val ρ = 0) := v (m.trim (u e).1.sub (u e).2)
  refine ⟨l.both (fun e => (y e).reports.restore m.paint.upper (u e).1),?_⟩
  intro p
  obtain ⟨q,g,r⟩ := (y p.1).silence p.2
  exact ⟨(u p.1).1.trans q,g,r⟩

theorem omitZero (l : Last L ((x.mask t).atRow 0) (view M 0 j) k)
    (y : (M j).r k = 0) (n : k ∉ A)
    (v : Safe M A φ ρ (L.erase k) s i x t j J w b P) :
    Safe M A φ ρ L s i x t j J w b
      (.fork (.add k (.lift A (M j) (.say (M k).e))) P) := by
  intro m
  have d := m.paint.special _ l.1 n
  have z := Sharp.direct (x := M k) (y := M j) m.paint.toBase
    d.unreachable m.early.reach (fun i _ => d.2 i)
  have g := Sharp.pick (x := x.mask t) m.paint.upper l (l.2.1.resolve_right
    (not_not.mpr y)) y z
  exact retire (mem_sdiff.mpr ⟨l.1,n⟩) v m (g.unmask m.paint.upper m.early.toClan)

theorem omitTemp (l : Last L ((x.mask t).atRow 0) (view M 0 j) k)
    (y : (M j).r k ≠ 0) (a : Ordinary A ((trial M x t j k).atRow 0))
    (n : k ∉ A) (v : Safe M A φ ρ (L.erase k) s i x t j J w b P) :
    Safe M A φ ρ L s i x t j J w b
      (.fork (.add k (.lift A (trial M x t j k) (.say (M k).e))) P) := by
  intro m
  have d := m.paint.special _ l.1 n
  have z := Sharp.direct (x := M k) (y := trial M x t j k) m.paint.toBase
    d.unreachable a (fun i _ => d.2 i)
  have g := Sharp.pick (x := M j) m.paint.upper (l.diff y) y
    (Col.diff_zero (i := k) (y := view M 0 j) ((x.mask t).atRow 0) y) z
  have u := Sharp.diff (x := x.mask t) k g
  exact retire (mem_sdiff.mpr ⟨l.1,n⟩) v m (u.unmask m.paint.upper m.early.toClan)

end FastLDMI.Arms.Dag.Safe
