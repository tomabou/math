import FastLDMI.Rebuild.Factor

/-!
# The equal-weight quotient on a positive branch

The same linear transformation is filtered at both ends. At the
upper end, its leading map from the Y side to the X side vanishes.
The remaining map on X is automatically invertible.
-/
open Matrix Finset Sum LDMI
open scoped Matrix
namespace FastLDMI.Polar
variable {V K : Type} [Field K] [Fintype V] [DecidableEq V]
  {A B : Change V K} {L : Matrix V V K} {q r : V → ℤ} {h k : V} {l : ℤ}

structure Along (q : V → ℤ) (k : V) (r : V → ℤ) (h : V) (l : ℤ) (A : Change V K) : Prop where
  base : Preserves q r A
  high : Preserves (grow q k l) (grow r h l) A

def prime (q : V → ℤ) (k : V) (r : V → ℤ) (h : V) (l : ℤ) (A : Change V K) :=
  lead (price (grow q k l)) (price (grow r h l)) A

theorem Along.inv (x : Along q k r h l A) : Along r h q k l A⁻¹ :=
  ⟨x.base.inv,x.high.inv⟩

theorem Along.mul {s : V → ℤ} {j : V} (x : Along q k r h l A) (y : Along r h s j l B) :
    Along q k s j l (A*B) := ⟨x.base.mul y.base,x.high.mul y.high⟩

theorem Along.filtered (x : Along q k r h l A) (p : 0 < l) (i j : V) :
    prime q k r h l A (spot (flat k) i) (other (flat h) j) = 0 := by
  rw [prime,lead_apply]
  split
  · rename_i e
    by_contra n
    have u := x.base.filtered n
    change scale (grow q k l) (flat k) i =
      (price (grow r h l) ∘ other (flat h)) j at e
    change scale q (flat k) i ≤ (price r ∘ other (flat h)) j at u
    rw [price_other,Pi.neg_apply,flat_scale,flat_scale] at e
    rw [price_other,Pi.neg_apply] at u
    omega
  rfl

def xBlock (k h : V) (A : Change V K) :=
  A.submatrix (spot (flat k)) (spot (flat h))

def FlatAction (k h : V) (A : Change V K) :=
  ∀ x, X k (A *ᵥ x) = xBlock k h A *ᵥ X h x

theorem dot_parts (J : Finset V) (u v : H V → K) :
    u ⬝ᵥ v = top J u ⬝ᵥ top J v + bot J u ⬝ᵥ bot J v := by
  rw [dotProduct,Fintype.sum_sum_type,dotProduct,dotProduct,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases t : i ∈ J <;> simp [top,bot,spot,other,t,add_comm]

theorem flat_action (u : ∀ i j, A (spot (flat k) i) (other (flat h) j) = 0) :
    FlatAction k h A := by
  intro x
  ext i
  change A (spot (flat k) i) ⬝ᵥ x = _
  rw [dot_parts (flat h),show bot (flat h) (A (spot (flat k) i)) = 0 from funext (u i),
    zero_dotProduct,add_zero]
  rfl

theorem Along.action (x : Along q k r h l A) (p : 0 < l) :
    FlatAction k h (prime q k r h l A) := flat_action (x.filtered p)

theorem FlatAction.unit (u : FlatAction k h A) (e : Iso A) :
    IsUnit (xBlock k h A).det := by
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_surjective_iff_isUnit]
  intro z
  obtain ⟨x,t⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    (A.isUnit_iff_isUnit_det.mpr e.unit) (put (flat k) z 0)
  exact ⟨X h x,by rw [← u x,t,X,top_put]⟩

theorem FlatAction.probe (u : FlatAction k h A) (e : Iso A) {r : V → K} (n : r ≠ 0) :
    (xBlock k h A)ᵀ *ᵥ r ≠ 0 := by
  have i := Matrix.mulVec_injective_iff_isUnit.mpr ((xBlock k h A)ᵀ.isUnit_iff_isUnit_det.mpr
    (by rw [det_transpose]; exact u.unit e))
  exact fun z => n (i (z.trans (mulVec_zero _).symm))

end FastLDMI.Polar
