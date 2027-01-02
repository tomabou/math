import NR53.BandService
import UMP.HIScaledPass

/-! Scaled coordinates are permitted only when they represent the
same linear test for each listed input support. The two scalar programs
use literally the same entries after the extension. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ladder.Bands
open Finset UMP.HI.Face.Stair UMP.HI.Face.Stair.Layout
open UMP.Root.UnitStep.Stack
variable {I W F : Type} {n r a b : ℕ} {L st tip : I → ℕ} {m : Menu I n}
  {Z : Finset (Fin r)}

variable [Fintype I] [LinearOrder I]

variable [Field F] {g : Fin n → I} {x : I → UMP.Selection n → W → F}
    {A : UMP.PairMatrix F r n} {s : UMP.Selection n}

open UMP.Shell.Chain
variable [DecidableEq F] {B₀ : Table I (W → F) F r}

open Ordinary
variable {u : Answer} {v : Feed F} {y : I → UMP.Selection n → W → F}

structure Prepared (L : I → ℕ) (m : Menu I n) (st tip : I → ℕ) (a : ℕ)
    (Z : Finset (Fin r)) (G : Matrix (Cell L m r) (Cell L m r) F)
    (v : Feed F) : Prop where
  numeric : (model L m st tip a Z).Raw (a+1) v.1.2 G
  count : (centralPairs L m st tip a Z).length = v.1.1.1
  list : (model L m st tip a Z).Lists (a+1) v.1.1.2 0 (centralPairs L m st tip a Z)
  lab : ∃ code, Tagged code v.2.1 L m st tip a Z
  inv : ∀ i : ↥Z, v.2.2 i.val = (model L m st tip a Z).addr 0 i

theorem rescaled (h : Completed A s Z) (lo : Lower A s Z (2*a+1))
    (hit : ∃ V U, Augment A s Z V U ∧ distance s V = 2*a+1)
    (c : Contracts B₀ g x (HI.completed.mp h) a)
    (ok : Genuine g L m) (nd : ∀ i j, (m i j).Nodup)
    (law : Law B₀) (cap : ∀ i, st i + L i ≤ 2*a+1) (bits : ∀ i, tip i ≤ 1)
    (grade : Complementary (2*a+1) (stage st (2*a+1)) B₀)
    (bi : Complementary 1 (exterior tip) B₀)
    (sp : Spans g m x F)
    (P : ∀ i, Side (x i) (m i) (part g s i) (L i) (tip i))
    (Q : ∀ i, Side (x i) (m i) (part g (univ \ s) i) (L i) (1 - tip i))
    (rep : MatchesMenu m x y)
    (input : Prepared L m st tip a Z (table B₀ y L m) v)
    (j₀ : Greedy.Marks u.1 s) (z₀ : Greedy.Marks u.2 Z)
    (pos : 0 < b) (sz : (a+1)*(b*b) ≤ r) :
    Produced A s Z a b u v := by
  obtain ⟨raw,count,list,⟨code,lab⟩,inv⟩ := input
  rw [← ok.table_extend B₀ x y] at raw
  exact produced h lo hit (c.rescale law rep.extend) ok nd law cap bits grade bi
    (sp.rescale rep.extend) (fun i => (P i).rescale (rep.extend i))
    (fun i => (Q i).rescale (rep.extend i)) pos sz raw count list lab inv j₀ z₀

end NR53.Ladder.Bands
