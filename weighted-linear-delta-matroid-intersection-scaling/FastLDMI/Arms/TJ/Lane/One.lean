import FastLDMI.Arms.TJ.Lane.Board

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Lane

variable {A I K : Type} [Fintype A] [LinearOrder A] [Fintype I] [LinearOrder I] [Field K]
    {a b : A} {i j k : I} {J : A → Board I K} {R : I → I → K}
    {ρ : I → K} {t w : Finset I}

variable {x y z : Idx A I} {S U : Finset (Idx A I)}
    {u : Col (Idx A I) K} {v : Col I K}

theorem touched
    (p : Two (columns J R ρ) S (columns J R ρ (pos i)) (columns J R ρ (pos j))) :
    ∃ a, src a ∈ S := by
  by_contra! e
  let u : Col (Idx A I) K := ⟨1,0,0⟩
  have y (i) : u.eval (columns J R ρ (pos i)) = 0 := by simp [u,Col.eval,pos_col]
  have n : Through (columns J R ρ) S u := by
    refine ⟨fun _ _ => rfl,?_⟩
    intro x
    induction x using Lane.cases with
    | u a => exact fun m => (e a m).elim
    | v i => exact fun _ => y i
  exact one_ne_zero (congrArg Col.f (p u n (y i) (y j)))

theorem format (o : Dag.Ordered (columns J R ρ))
    (p : Two (columns J R ρ) S (columns J R ρ (pos i)) (columns J R ρ (pos j))) :
    ∃ a, S = bundle a (pull S) := by
  obtain ⟨a,m⟩ := touched p
  obtain ⟨u,-,y,-⟩ := p.solve o (Star.unitVec K (src a)) 0 0
  have w := y _ m
  simp only [src_eval] at w
  refine ⟨a,bundle_of (fun b => ⟨fun t => ?_,fun e => e ▸ m⟩)⟩
  have n := y _ t
  by_contra g
  simp [g] at w n
  exact one_ne_zero (w.symm.trans n)

end Lane

end
end FastLDMI.Arms.TJ
