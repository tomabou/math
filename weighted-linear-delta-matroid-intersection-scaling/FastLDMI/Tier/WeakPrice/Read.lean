import FastLDMI.Tier.WeakPrice.Rise

/-! # WP3 for the full set of old readings restricted to one subproblem -/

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


theorem same_contacts (e : Trial.EqualOn c G F) (d : Trial.EqualOn c X₁ X) :
    Trial.EqualOn c (splice G + X₁) (splice F + X) := by
  intro i j a b
  rw [Matrix.add_apply,Matrix.add_apply,splice,splice,Matrix.sub_apply,Matrix.sub_apply,
    transpose_apply,transpose_apply,e _ _ a b,e _ _ b a,d _ _ a b]

theorem old_link (b : Rows σ G) (e : Weak.Compatible p q G) :
    Respects (-(setPrice σ q p)) (setPrice σ q p) (splice G) := by
  apply b.price
  intro i j n
  rw [setPrice,if_pos (b n).1,setPrice,if_neg (b n).2]
  exact e n

theorem cast_read (a : IsUnit A.det) (s : Stationary σ A) (b : Rows σ G)
    (X : Matrix V V K) (L : Polar.Change V K) :
    slide (splice G) * cast A X L = cast A (splice (G*A) + X) L := by
  rw [cast,←Matrix.mul_assoc,slide_basis a,s.splice_act b,
      Matrix.mul_assoc,←Matrix.mul_assoc (slide _),slide_mul,cast]

theorem shield_read (v : Track σ x.m x.q k q A X₀) (a : σ i = i)
    (s : Rows σ G) (h : Weak.Compatible p q G)
    (e : Trial.EqualOn c (G*A) F) (d : Trial.EqualOn c X₀ X) :
    Shield x σ X F p c i := by
  refine ⟨A,_,v.unit,same_contacts e d,?_⟩
  intro L J w u
  have r := send_start v a u
  refine ⟨setPrice σ q p,?_⟩
  have q₀ := r.budget.push r.iso (slide_preserves (splice_alt G) (old_link s h))
  rw [cast_read v.unit v.fixed s] at q₀
  exact q₀

end
end FastLDMI.Tier.WeakPrice
