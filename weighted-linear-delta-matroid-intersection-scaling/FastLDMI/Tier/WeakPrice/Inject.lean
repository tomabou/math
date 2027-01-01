import FastLDMI.Tier.WeakPrice.Lift

/-! # WP3 for the contact of a detached old child with its complement -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.WeakPrice
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {z : Store V K} {R : Matrix V V K} {f u : Action V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}

variable {w l : ℤ} {k : V → V}

variable {g₁ g₂ : V → V} {q₁ q₂ : V → ℤ}

variable {X₀ X₁ : Matrix V V K}


theorem Lower.inject (v : Lower σ k h p q G)
    (e : Alt X₁) (d : Between k X₁) (b : Blank σ X₁)
    (s : Stationary σ A) (u : IsUnit A.det)
    (X₀ B : Matrix V V K) (L : Polar.Change V K) :
    cast B X₁ (Polar.basis (liftBy G) * cast A X₀ L) =
      cast (B * (liftBy G*A)) (splice (G*X₁*A) + (Aᵀ * X₁ * A + X₀)) L := by
  have z : IsUnit (liftBy G * A).det := by
    rw [det_mul]; exact (lift_unit v.rows).mul u
  have w : Polar.basis (liftBy G) * cast A X₀ L = cast (liftBy G * A) X₀ L := by
    rw [cast,←Matrix.mul_assoc,basis_mul,cast]
  rw [w,cast_mul z,transpose_mul,Matrix.mul_assoc (Aᵀ),Matrix.mul_assoc (Aᵀ),
    ←Matrix.mul_assoc (_ᵀ * X₁),v.shear e d,Matrix.add_mul,
    Matrix.mul_add,←Matrix.mul_assoc (Aᵀ),s.splice_act (v.new_rows b e),Matrix.mul_assoc (Aᵀ),
    add_assoc]

theorem shield_contact
    (v : Track σ x.m x.q k q A X₀) (z : Track σ k q g₁ q₁ B X₁)
    (a : σ i = i)
    (s : Lower σ k h p q G) (e : Alt X₁) (d : Between k X₁) (b : Blank σ X₁)
    (f : Trial.EqualOn c (G*X₁*A) F)
    (t₀ : Trial.EqualOn c (Aᵀ*X₁*A+X₀) X) :
    Shield x σ X F p c i := by
  have u : IsUnit (B * (liftBy G*A)).det := by
    rw [det_mul,det_mul]; exact z.unit.mul ((lift_unit s.rows).mul v.unit)
  refine ⟨_,_,u,same_contacts f t₀,?_⟩
  intro L J w y
  have p₀ := send_start v a y
  obtain ⟨r,_,q₀⟩ := z.send h (s.lift_live z.first a p₀)
  rw [s.inject e d b v.fixed v.unit] at q₀
  exact ⟨_,q₀.budget⟩

end
end FastLDMI.Tier.WeakPrice
