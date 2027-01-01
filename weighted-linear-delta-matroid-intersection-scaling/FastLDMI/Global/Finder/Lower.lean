import FastLDMI.Global.Finder.Unchanged

/-! # Strict price margin in the representation under a reused fan -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {V U G T I K J : Type} [Fintype V] [Fintype U] [Fintype G] [DecidableEq V]
    [DecidableEq U] [DecidableEq G] [Field K]
namespace Quiet
open Unroll Replay
variable {P Q : Input V K} {C : V → Prop} {h k : V} {e : U → V}
    {L M O N A : Matrix V V K} {D : Finset V} {x : Bed V K} {y : Store V K}
    {l : ℤ} {q r : V → ℤ} {f g : V → K} {τ σ : Twig V K} {i j : V}
    {X : Prop} {B Z Y : Stripe V K} {s : Event V K} {act : Replay.Action V K}

theorem deflate (b : Branch P C h q L l f x M)
    (s : Span C e) {j : U} (v : e j = h)
    (u : Update (P.tile e q L) (Q.tile e r N) (changeOn P Q e L))
    (a : Firm j (P.tile e q L)) (a' : Firm j (Q.tile e r N)) :
    Vacant (x.q ∘ e) (changeOn P Q e M) := by
  have p := u.filtered
  have z := u.blank a a'
  rw [show (P.tile e q L).q = q ∘ e from rfl,b.price s v] at p z
  have t := (vacant u.alt b.positive p z).fan (b.row s v).compatible.filt
  have m := (b.row s v).compatible.unit
  have id (F A : Matrix U U K) (w : IsUnit F.det) :
      Fᵀ * (Table.inBasis F A) * F = A := by
    rw [Table.inBasis,← Matrix.mul_assoc,← Matrix.mul_assoc,← transpose_mul,
      nonsing_inv_mul _ w,transpose_one,Matrix.one_mul,Matrix.mul_assoc,nonsing_inv_mul _ w,
      Matrix.mul_one]
  rw [changeOn,b.map s j v,Arbor.inBasis_mul,id _ _ m] at t
  exact t

theorem strict_contact (b : Surface P C x O) {y : Bed V K} (b' : Surface Q C y N)
    (s : Span C e) (a : Agrees C x.q y.q O N) (p : ∀ i, C i → y.m i = x.m i)
    (v : Vacant (x.q ∘ e) (changeOn P Q e O)) :
    ∀ i j, C i → C j → tight y.q y.B i j = tight x.q x.B i j := by
  intro i j t u
  obtain ⟨i,rfl⟩ := s.fill i t
  obtain ⟨j,rfl⟩ := s.fill j u
  rw [tight_apply,tight_apply,a.1 _ t,a.1 _ u]
  split
  case isFalse => rfl
  rename_i h
  have w := congrArg (fun Z : Matrix U U K => Z i j) v.clear
  have d : Table.inBasis (O.submatrix e e) (-(Q.mat.submatrix e e)) -
      Table.inBasis (O.submatrix e e) (-(P.mat.submatrix e e)) = changeOn P Q e O := by
    unfold changeOn Table.inBasis
    rw [← Matrix.sub_mul,← Matrix.mul_sub,neg_sub_neg]
  simp only [← d,tight_apply,Function.comp_apply,h,↓reduceIte,Matrix.sub_apply,Matrix.zero_apply] at w
  change (y.B.submatrix e e) i j = (x.B.submatrix e e) i j
  rw [b'.contact s,b.contact s,a.matrix s]
  simp only [exterior,Matrix.of_apply,Function.comp_apply,p _ t,p _ u,sub_eq_zero.mp w]

end Quiet

end
end FastLDMI.Global.Finder
