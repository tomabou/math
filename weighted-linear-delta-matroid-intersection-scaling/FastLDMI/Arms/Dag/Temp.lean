import FastLDMI.Arms.Dag.Branches

/-! # Correctness of comparison scripts, including the temporary column -/
open Finset
namespace FastLDMI.Arms.Dag

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {s t w r A L J R : Finset I} {i j k a b c : I} {φ : I → I}
    {M : I → Symbol I K} {x y z : Symbol I K} {ρ : I → K}
    {P Q : Script I K}

theorem Safe.temp (l : Last L ((x.mask t).atRow 0) (view M 0 j) k)
    (y : (M j).r k ≠ 0) (a : Ordinary A ((trial M x t j k).atRow 0))
    (n : k ∈ A)
    (u : Safe M A φ ρ L ∅ k (trial M x t j k) (color A φ (φ k)) (φ k) R w c P)
    (v : Safe M A φ ρ R t j (M j) w c J r b Q) :
    Safe M A φ ρ L s i x t j J (s ∪ r) b
      (.fork (firstPart M A φ k P) (.lift w (trial M x t j k) Q)) := by
  intro m
  have p := m.paint.root (m.paint.fixed _ n)
  have o := u (m.first_temp l n y a)
  have z := Sharp.lift (x := M k) m.paint.upper p.toClan m.paint.sub
    (m.paint.entry _ n) (m.paint.active _ n) o.reports.rev
  have q := Sharp.pick (x := M j) m.paint.upper (l.diff y) y
    (Col.diff_zero (i := k) (y := view M 0 j) ((x.mask t).atRow 0) y) z
  have e₀ := Sharp.diff (x := x.mask t) k q
  have second (e : P.Silent ρ) := v ((m.trim (o.silence e).1.sub (o.silence e).2.1).after_temp
    (l.trim (o.silence e).1.sub ((o.silence e).2.1 n)) n y (o.silence e).2.2)
  refine ⟨(e₀.unmask m.paint.upper m.early.toClan).both ?_,?_⟩
  · intro e
    obtain ⟨f,j₁,g⟩ := o.silence e
    have pass := Sharp.lift (x := trial M x t j k) m.paint.upper g.root.toClan j₁
      g.first a (second e).reports.rev
    have pass' := Sharp.diff (x := x.mask t) k pass.rev
    exact (pass'.restore m.paint.upper f).unmask m.paint.upper m.early.toClan
  intro e
  obtain ⟨f,j₁,g⟩ := o.silence e.1
  obtain ⟨f',j₂,g'⟩ := (second e.1).silence e.2
  have n₁ := f.trans f'
  exact ⟨n₁,j₂,(m.trim n₁.sub j₂).finish_temp (l.trim n₁.sub (j₂ n)) n y
    (g.trim f'.sub) g'⟩

theorem Duel.safe (d : Duel M A φ L s i x t j J w b P) (ρ : I → K) :
    Safe M A φ ρ L s i x t j J w b P := by
  induction d with
  | dark a v => exact Safe.dark a v
  | leaf _ l => exact Safe.leaf l
  | outside _ _ _ n v => exact Safe.outside n v
  | omitZero _ l y n _ ih => exact Safe.omitZero l y n ih
  | omitTemp _ l y a n _ ih => exact Safe.omitTemp l y a n ih
  | pair _ l y n z _ _ ih₁ ih₂ => exact Safe.pair l y n z ih₁ ih₂
  | temp _ l y a n _ _ ih₁ ih₂ => exact Safe.temp l y a n ih₁ ih₂

theorem Duel.endpoints (d : Duel M A φ L s i x t j J w b P)
    (m : Matchup (view M 0) A L φ s i (x.atRow 0) t j) :
    Fade (view M 0) L J ∧ A ⊆ J ∧
      Joined (view M 0) A J φ s i (x.atRow 0) t j (view M 0 j) w b :=
  (d.safe 0 m).silence (P.silent_zero)

end FastLDMI.Arms.Dag
