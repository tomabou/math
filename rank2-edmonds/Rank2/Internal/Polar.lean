import Rank2.Internal.Palette

/-! The products have constant term one, so the final scalar
denominator in the two-order case has constant term b-a. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star
open Cut Transfer Pencil

variable {m : ℕ} {K : Type} [Field K] {i j k : Fin m} {W : Cells m K}
    {D : Frames m K} {h x y : Fin m → K} {z : Col K} {a b c d t : K} {A S : Mid m K}
    {u v : State m K} {M N : Mat2 K}

def formalX (K : Type) [Field K] (m : ℕ) := disp (Support.all m) (0 : Fin m → K)

theorem at_var (K : Type) [Field K] (i : Fin m) : At 0 (formalX K m i) 0 := by
  refine ⟨1,variableAt (Support.all m) (0 : Fin m → K) i,map_one _,?_,?_⟩
  · rw [map_one,mul_one]; rfl
  · simp [variableAt,Support.all]

def amplified (h : Fin m → K) := amp (formalX K m) ((liftHom m K) ∘ h)

theorem at_amplified (h : Fin m → K) (i : Fin m) : At 0 (amplified h i) 0 := by
  have he := (At.const 0 (h i)).mul (at_var K i)
  rw [mul_zero] at he; exact he

theorem at_den (k : Fin m) (p : K) :
    1-formalX K m k * liftHom m K p ≠ 0 := by
  exact ((At.one 0).sub ((at_var K k).mul (At.const 0 p))).ne_zero (by simp)

theorem amp_scale (x h : Fin m → K) : scales (amp x h) = scales h * scales x := by
  ext i j
  by_cases he : i = j <;> simp [scales,amp,he]

theorem amp_regular (A : Mid m K) (h : Fin m → K) :
    regular (A.map (liftHom m K)) (scales (amplified h)) := by
  have ht := disp_regular (A * scales h) (Support.all m) 0
  rw [regular,Matrix.map_mul,scales_map,Matrix.mul_assoc] at ht
  rw [regular,amplified,amp_scale]; exact ht

theorem at_factor (A : Mid m K) (h : Fin m → K) (a : K) (i : Fin m) :
    At 0 (factor (A.map (liftHom m K)) (amplified h) (liftHom m K a) i) 1 := by
  have hd := At.const (0 : Fin m → K) (diag (block A i i))
  have he := (At.one 0).add (((At.const 0 a).sub hd).mul (at_amplified h i))
  rw [mul_zero,add_zero] at he; exact he

theorem at_accum (A : Mid m K) (h : Fin m → K) (a : K) (k : Fin m) :
    At 0 (accum (A.map (liftHom m K)) (amplified h) (liftHom m K a) k) 1 := by
  unfold accum
  generalize leafset k = U
  induction U using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact At.one _
  | @insert i U hi ih =>
    rw [Finset.prod_insert hi]
    simpa only [one_mul] using (at_factor A h a i).mul ih

theorem Ordered.cross_eq (ho : Ordered A k M a b) (hv : Responds A v y z)
    (hd : ∀ i, i ≠ k → Pure (block A i i)) (hy : y k = 0)
    (hn : accum A y a k*b-accum A y b k*a ≠ 0) :
    cross z (∑ j, v j) = 0 := by
  have hh := congrArg (cross z) (ho.eq hv hd hy)
  rw [cross_right,cross_right,cross_add,cross_add,cross_self,cross_right,cross_right] at hh
  apply (mul_eq_zero.mp (show (accum A y a k*b-accum A y b k*a)*cross z (∑ j, v j) = 0
    from ?_)).resolve_left hn
  linear_combination hh

theorem Ordered.at_ne (ho : Ordered A k M a b) (h : Fin m → K) :
    let e := liftHom m K
    accum (A.map e) (amplified h) (e a) k * e b -
      accum (A.map e) (amplified h) (e b) k * e a ≠ 0 := by
  exact (((at_accum A h a k).mul (At.const 0 b)).sub
    ((at_accum A h b k).mul (At.const 0 a))).ne_zero (by simpa using sub_ne_zero.mpr ho.distinct.symm)

end Rank2.Internal.Star
