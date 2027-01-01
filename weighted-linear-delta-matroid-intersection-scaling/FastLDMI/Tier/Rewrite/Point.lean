import FastLDMI.Tier.Rewrite.Leaf

/-! # Reinstating an exposed singleton, with or without consumption -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Rewrite
open Polar Arbor Sectional
noncomputable section
variable {V U I K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq U] [Fintype U] [DecidableEq I] [Fintype I]
  {C E : V → Prop} {a : U → V} {f : V → K} {l t : ℤ}
  {h i j b : V} {h₀ h₁ h₂ : U} {u : Store V K} {x : Bed V K}
  {P Q P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {o o' p q w : V → ℤ} {L B J : Matrix V V K} {c : V → Twig V K} {y : Twig V K}
  {J₀ : Finset U} {D : Finset V}

variable {S : Selection V K}

open Traverse
variable {d : Axis V} {z : Traverse.State V K} {θ : V → V}
  {H₀ : Matrix V V K} {O : Polar.Change V K}
  {G : Batch.Deck V K}


theorem singleton_map (u : Atom P Y C M L J) (v : OrdinaryPoint (P.plain L) C h J)
    (s : Span C a) : block a M = 1 := by
  have w (i : U) : a i = h := (v.singleton _).mp (s.mem i)
  have t : J.submatrix a a = 1 := by
    ext i j
    have n := s.inj ((w i).trans (w j).symm)
    simp [one_apply,n,w,v.read]
  have g : L.submatrix a a = 0 := by
    ext i j; simp [w,u.alt.diag]
  rw [u.coord s,t,g,screen,basis_one,neg_zero,slide_zero,Matrix.one_mul]

theorem point (g : Boundary S C P q p M N 0 B D)
    (t : ∀ i, C i → (i ∈ S.pick ↔ i ∈ D))
    (a : ∀ i, C i → S.terminal i = q i)
    (b : ∀ i, C i → Z.owner i = none)
    (u : Atom P Y C M L J) (v : OrdinaryPoint (P.plain L) C h J) :
    Back S C P q Z h p N .point := by
  have y : C h := (v.singleton _).mpr rfl
  have n : S.book.mate h = h := (g.mate h y).trans v.fixed
  refine ⟨0,?_,Balanced.by_point ?_,.point (X:=L) (L:=J)
    ⟨b,fun _ _ => rfl,u.alt,?_⟩ ⟨v.singleton,n,v.read⟩⟩
  · intro i c; rw [(v.singleton i).mp c,n]
  · intro i c
    rw [(v.singleton i).mp c]
    simp only [tally,u.zero _ y,Pi.zero_apply,Selection.bill,Selection.amount,n,if_pos rfl,
      a _ y,t _ y,g.price _ y,flipPrice]
    split_ifs <;> omega
  intro U _ _ a s
  have z : B.submatrix a a = 0 := by
    ext i j
    have f := s.inj (((v.singleton _).mp (s.mem i)).trans
      ((v.singleton _).mp (s.mem j)).symm)
    subst j; exact (g.legal s).1.diag _
  have e : (0 : Matrix V V K).submatrix a a = 0 := rfl
  rw [←u.coord s,g.map s,same_pull s t,z,e,neg_zero,slide_zero,Matrix.one_mul,
    Matrix.mul_one,singleton_map u v s,Matrix.mul_one,turn_twice]

end
end FastLDMI.Tier.Rewrite
