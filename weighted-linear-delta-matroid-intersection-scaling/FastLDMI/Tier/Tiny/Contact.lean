import FastLDMI.Tier.Tiny.Write

/-! # Off-diagonal congruence and simultaneous action on unrelated rows -/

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


open Trial Pulse Isle

def inputs (X B : Matrix V V K) : Matrix (V ⊕ V) V K := Matrix.of (Sum.elim X B)

variable {E : Matrix (V ⊕ V) V K} {l : List V}

theorem away (f : Confined c A) (u : IsUnit A.det) (i : W) (j : V) (t : ¬c j)
    (R : Matrix W V K) : (R * A⁻¹) i j = R i j := by
  rw [Matrix.mul_apply]
  simp [(confined_inv f u).column t,one_apply]

theorem sameRow (f : Confined c A) (u : IsUnit A.det)
    (p : ¬c i) (j : V) (X : Matrix V V K) :
    Table.inBasis A X i j = (X * A⁻¹) i j := by
  rw [Table.inBasis,Matrix.mul_assoc]
  exact (confined_inv f u).entry p _ _

theorem contact (f : Confined c A) (u : IsUnit A.det)
    (k : Columns c (inputs X B) E A) (a : Alt X)
    (w : ∀ i j, c i → c j → X i j = 0) (i j : V) (p : c j) :
    E (inl i) j = Table.inBasis A X i j := by
  rw [k _ _ p]
  change (X*A⁻¹) i j = _
  by_cases h : c i
  · have g : Trial.EqualOn c X 0 := w
    have r := g.change (confined_inv f u) _ _ h p
    rw [Matrix.mul_zero,Matrix.zero_mul] at r
    rw [Table.inBasis,r,Matrix.mul_apply]
    refine sum_eq_zero fun y _ => ?_
    dsimp only
    by_cases t : A⁻¹ y j = 0
    · rw [t,mul_zero]
    rw [w _ _ h ((confined_inv f u).internal p t),zero_mul]
  rw [sameRow f u h]

theorem bothWrite_ok (r : Axis V) (d : l.Nodup) (m : ∀ i, i ∈ l ↔ c i)
    (f : Confined c A) (u : IsUnit A.det)
    (k : Columns c (inputs X B) E A) (a : Alt X)
    (w : ∀ i j, c i → c j → X i j = 0) :
    (bothWrite r l X E).val = Table.inBasis A X := by
  ext i j
  rw [bothWrite_val r d]
  split
  · next h => exact contact f u k a w _ _ ((m _).mp h)
  next h =>
    split
    · next v =>
        rw [contact f u k a w _ _ ((m _).mp v)]
        exact ((Table.inBasis_alt a A).skew _ _).symm
    next v =>
      rw [sameRow f u (mt (m _).mpr v),away f u _ _ (mt (m _).mpr h)]

theorem overwrite_ok (r : Axis V) (d : l.Nodup) (m : ∀ i, i ∈ l ↔ c i)
    (f : Confined c A) (u : IsUnit A.det)
    (k : Columns c (inputs X B) E A) :
    (overwrite r l B (fun i j => Pulse.cell E (inr i) j)).val = B*A⁻¹ := by
  ext i j
  rw [overwrite_val r d]
  split
  · next h => exact k (inr i) j ((m _).mp h)
  next h => rw [away f u _ _ (mt (m _).mpr h)]

end
end FastLDMI.Tier.Tiny
