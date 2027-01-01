import FastLDMI.Blocking.Pipe.Wide.SwitchBound

namespace FastLDMI.Blocking.Tree.Tier.Wide
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section
set_option synthInstance.maxSize 1800

open Sum Global.Finder Boarding
variable {K T I : Type} [Field K] [DecidableEq K] [Fintype T] [Fintype I]
  [DecidableEq T] [DecidableEq I] {N n i j k m w L t b a q C G p r : ℕ}
  {s : Global.Finder.Slots (Axes T I)} {H D E U Z : Finset (Axes T I)}
  {B : Matrix (Axes T I) (Axes T I) K} {x y z : Axes T I}
  {S R : Finset T} {o : Board T (Axes T I) N} {u v : Fin N}
  {Q W F J P : Finset (Fin N)}


open Board Tips
namespace Combined
variable {ll : Axis (Axes T I)} {tt : Axis T}
  {d : Curve.Sizes} {ω : BandInput.Swift.Reader} {θ : MM.Kernels} {X : Tools}
  {A : Mat (Axes T (Axes T I)) K} {E₀ : MM.Seed} {Z₀ : Format.Kit}
  {ε : ℝ}
variable {p₀ p₁ : Compressed.Catalog} {a₀ a₁ : ℝ}
open Scaling


theorem join (a : Mounted.Uniform p₀ a₀ ε) (b : Epoch.Mounted.Uniform p₁ a₁ ε)
  (h : 0 < ε)
  (test : Test) : Compressed.Uniform (combine test p₀ p₁) (a₀+a₁+1001) ε := by
  have ha := a.pos
  have hb := b.pos
  refine ⟨by positivity,det test a b,?_⟩
  intro T I K _ _ _ _ _ _ tt ll s H B live G n m w shape rng _ alt clean g l y r u
  have pn := g.trans_le l
  have pw : 0 < w := by by_contra! e;rw [show w=0 by omega] at u;simp at u;omega
  by_cases q : G^40 ≤ n^7
  · obtain ⟨S,U,i,⟨t,o,c⟩,v⟩ := a.run tt ll live shape q alt clean g l y r u
    have f := pay (G:=G) test h ha (by linarith : a₀+1001 ≤ a₀+a₁+1001) pn pw c
    refine ⟨S,U,i,⟨_,?_,f⟩,v⟩
    exact dispatch_run (which:=fun input : Mat (Axes T (Axes T I)) K × Finset T × ℕ => (test.run n input.2.2).value)
      (run:=route p₀ p₁ tt ll n s H) (price:=fun input => charge test n input.2.2)
      (input:=(rearrange s B,live,G)) (b:=true) ((test.value n G).trans (decide_eq_true q)) o
  have m₀ : Epoch.Schedule.Useful n G H.card := rng.resolve_left (fun r => q r.1)
  obtain ⟨S,U,i,⟨t,o,c⟩,v⟩ := b.run tt ll live shape m₀ alt clean g l y r u
  have f := pay (G:=G) test h hb (by linarith : a₁+1001 ≤ a₀+a₁+1001) pn pw c
  refine ⟨S,U,i,⟨_,?_,f⟩,v⟩
  exact dispatch_run (which:=fun input : Mat (Axes T (Axes T I)) K × Finset T × ℕ => (test.run n input.2.2).value)
    (run:=route p₀ p₁ tt ll n s H) (price:=fun input => charge test n input.2.2)
    (input:=(rearrange s B,live,G)) (b:=false) ((test.value n G).trans (decide_eq_false q)) o

end Combined

end
end FastLDMI.Blocking.Tree.Tier.Wide
