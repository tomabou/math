import FastLDMI.Tier.Tiny.Embed

/-! # Ambient formulas for the patch and transformed external columns -/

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


open Trial
open scoped Classical

def Columns (c : V → Prop) (E E' : Matrix W V K) (A : Matrix V V K) :=
  ∀ i j, c j → E' i j = (E * A⁻¹) i j

def BlockLaw (c : V → Prop) (x y : Store V K) (L M : Polar.Change V K)
    (A : Matrix V V K) : Prop :=
  let e := (Subtype.val : Subtype c → V)
  slide (y.B.submatrix e e) * block e M = Polar.basis (A.submatrix e e) * block e L

structure Piece (c : V → Prop) (x y : Store V K) (L M : Polar.Change V K)
    (A : Matrix V V K) : Prop where
  unit : IsUnit A.det
  fixed : Confined c A
  price : ∀ i j, c i → c j → A⁻¹ i j ≠ 0 → x.q i ≤ y.q j
  map : BlockLaw c x y L M A

theorem law (u : IsUnit A.det) (r : Split c c A)
    (s : Split c c y.B)
    (b : BlockLaw c x y L M A) :
    let e := (Subtype.val : Subtype c → V)
    block e (slide y.B * M) = block e (Polar.basis A * L) := by
  have e := Span.subtype c
  dsimp only
  rw [block_mul e (split_slide s),sub_slide e,block_mul e (split_basis r),sub_basis e r u]
  exact b

theorem columns {E E' : Matrix W V K} (s : Span c e)
    (u : IsUnit A.det) (r : Split c c A)
    (t : E'.submatrix id e = E.submatrix id e * (A.submatrix e e)⁻¹) :
    Columns c E E' A := by
  rw [← sub_inverse s r u,← restrict_right s r.inverse] at t
  intro i j p
  obtain ⟨k,rfl⟩ := s.fill j p
  exact congrFun (congrFun t i) k

theorem localized {E E' : Matrix W V K}
    (z : Cross c x y L M E E') :
    ∃ A, Piece c x y L M A ∧ Columns c E E' A := by
  classical
  let e := (Subtype.val : Subtype c → V)
  have b : Span c e := Span.subtype c
  obtain ⟨H,u,a,g,t⟩ := z b
  let T := extendById c H
  have v : IsUnit T.det := extension_unit H u
  have p : Confined c T := (extension H).1
  have r := confined_split p
  have m : T.submatrix e e = H := (extension H).2
  refine ⟨T,⟨v,p,?_,?_⟩,columns b v r ?_⟩
  · rw [← m,← sub_inverse b r v] at a
    intro i j hi hj w
    exact @a ⟨i,hi⟩ ⟨j,hj⟩ w
  · change slide (y.B.submatrix e e) * block e M = Polar.basis (T.submatrix e e) * block e L
    rw [m]; exact g
  rw [m]; exact t

end
end FastLDMI.Tier.Tiny
