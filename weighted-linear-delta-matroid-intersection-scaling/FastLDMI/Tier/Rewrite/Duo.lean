import FastLDMI.Tier.Rewrite.Leaf

/-! # A scalar formula for a two-coordinate inverse transpose -/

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


def adj (m : V → V) (R : Matrix V V K) : Matrix V V K :=
  Matrix.of fun i j => if i = j then R (m i) (m i) else -R j i

def denominator (m : V → V) (R : Matrix V V K) (i : V) :=
  R i i * R (m i) (m i) - R i (m i) * R (m i) i

def invPair (m : V → V) (R : Matrix V V K) : Matrix V V K :=
  Matrix.of fun i j => adj m R i j / denominator m R i

structure Duo (C : V → Prop) (m : V → V) (h : V) : Prop where
  two : ∀ i, C i ↔ i = h ∨ i = m h
  ne : h ≠ m h
  invol : m (m h) = h

namespace Duo
variable {m : V → V} (g : Duo C m h)
include g
omit [Fintype V]

theorem here : C h := (g.two _).mpr (Or.inl rfl)

theorem there : C (m h) := (g.two _).mpr (Or.inr rfl)

theorem splitAt (s : Span C a) (x : a h₀ = h) (y : a h₁ = m h) (i : U) :
    i = h₀ ∨ i = h₁ := by
  rcases (g.two _).mp (s.mem i) with b|b
  · exact Or.inl (s.inj (b.trans x.symm))
  exact Or.inr (s.inj (b.trans y.symm))

theorem two_sum {Z : Type} [AddCommMonoid Z] (s : Span C a) (x : a h₀ = h)
    (y : a h₁ = m h) (f : U → Z) :
    (∑ i, f i) = f h₀ + f h₁ := by
  have n : h₀ ≠ h₁ := by rintro rfl; exact g.ne (x.symm.trans y)
  have z : (univ : Finset U) = {h₀,h₁} := by
    ext i; simp [g.splitAt s x y i]
  rw [z,sum_pair n]

theorem adj_mul (s : Span C a) (R : Matrix V V K) :
    (adj m R).submatrix a a * (R.submatrix a a)ᵀ =
      denominator m R h • (1 : Matrix U U K) := by
  obtain ⟨i,x⟩ := s.fill _ g.here
  obtain ⟨j,y⟩ := s.fill _ g.there
  have n : i ≠ j := by rintro rfl; exact g.ne (x.symm.trans y)
  ext u v
  rw [Matrix.mul_apply,g.two_sum s x y]
  rcases g.splitAt s x y u with rfl|rfl <;> rcases g.splitAt s x y v with rfl|rfl <;>
    simp [adj,denominator,one_apply,x,y,g.invol,g.ne,g.ne.symm,n,n.symm] <;> ring

theorem denominator_ne (s : Span C a) (r : IsUnit (L.submatrix a a).det) :
    denominator m L h ≠ 0 := by
  intro z
  have v := g.adj_mul s L
  have q : (adj m L).submatrix a a = 0 := by
    have u : IsUnit (L.submatrix a a)ᵀ.det := by rw [det_transpose]; exact r
    rw [← Matrix.mul_one ((adj m L).submatrix a a),←mul_nonsing_inv _ u,
      ←Matrix.mul_assoc,v,z,zero_smul,Matrix.zero_mul]
  obtain ⟨i,x⟩ := s.fill _ g.here
  obtain ⟨j,y⟩ := s.fill _ g.there
  have t : L.submatrix a a = 0 := by
    ext u v
    have b := congrArg (fun A => A i i) q
    have c := congrArg (fun A => A i j) q
    have d := congrArg (fun A => A j i) q
    have e := congrArg (fun A => A j j) q
    simp [adj,x,y,g.invol,g.ne,g.ne.symm] at b c d e
    rcases g.splitAt s x y u with rfl|rfl <;> rcases g.splitAt s x y v with rfl|rfl <;>
      simp [x,y,b,c,d,e]
  have w := congrArg (fun A => A i i) (mul_nonsing_inv (L.submatrix a a) r)
  simp [t] at w

theorem inverse (s : Span C a) (r : IsUnit (L.submatrix a a).det) :
    (invPair m L).submatrix a a = ((L.submatrix a a)⁻¹)ᵀ := by
  have b : (invPair m L).submatrix a a =
      (denominator m L h)⁻¹ • (adj m L).submatrix a a := by
    ext i j
    have q : denominator m L (a i) = denominator m L h := by
      rcases (g.two _).mp (s.mem i) with y|y
      · rw [y]
      rw [y,denominator,denominator,g.invol]; ring
    simp [invPair,q,div_eq_inv_mul]
  rw [b,←Matrix.mul_one ((denominator m L h)⁻¹ • (adj m L).submatrix a a),
    ←show (L.submatrix a a)ᵀ * ((L.submatrix a a)⁻¹)ᵀ = 1 by
      rw [← transpose_mul,nonsing_inv_mul _ r,transpose_one],
    ←Matrix.mul_assoc,Matrix.smul_mul,g.adj_mul s,smul_smul,inv_mul_cancel₀ (g.denominator_ne s r),
    one_smul,Matrix.one_mul]

end Duo

end
end FastLDMI.Tier.Rewrite
