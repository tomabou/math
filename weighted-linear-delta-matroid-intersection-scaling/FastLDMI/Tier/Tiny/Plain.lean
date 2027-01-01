import FastLDMI.Tier.Trail.Marked
import FastLDMI.Tier.Exit
import FastLDMI.Tier.Clip.Change

/-! # The ordinary problem underneath a single unsealed support -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Tiny
open Polar Arbor Sectional Trail
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {v : Twig V K} {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


theorem extend (c : V → Prop) [Fintype (Subtype c)] {A : Matrix (Subtype c) (Subtype c) K}
    (a : Alt A) :
    ∃ X : Matrix V V K, Alt X ∧ X.submatrix Subtype.val Subtype.val = A := by
  classical
  let X : Matrix V V K := Matrix.of fun i j =>
    if u : c i then if v : c j then A ⟨i,u⟩ ⟨j,v⟩ else 0 else 0
  refine ⟨X,⟨?_,?_⟩,?_⟩
  · intro i
    by_cases t : c i <;> simp [X,t,a.diag]
  · intro i j
    by_cases t : c i <;> by_cases u : c j <;> simp [X,t,u]
    exact a.skew _ _
  ext i j
  simp [X,i.property,j.property]

theorem component (w : Stored P Y c h q M v) (u : EmptyOn Y c) :
    ∃ X : Matrix V V K, Alt X ∧ Component c M X := by
  classical
  let g := Subtype.val (p:=c)
  have s := Span.subtype c
  obtain ⟨i,n⟩ := s.fill _ w.face.center
  have b : Iso (block g M) := (w.face.good s i n).iso
  have t := projects_of_free ((w.free u).sub s)
  obtain ⟨A,a,p⟩ := graph_form b t
  obtain ⟨X,j,x⟩ := extend c a
  refine ⟨X,j,?_⟩
  intro U _ _ e r
  obtain ⟨β,d⟩ := r.equiv s
  have y : g ∘ β = e := funext d
  rw [← y,← block_block,p,z_sub,←x]
  exact Arbor.screen_reindex β _ _

end
end FastLDMI.Tier.Tiny
