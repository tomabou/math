import Rank2.Large.Layer
import Rank2.Large.ReachSpec

/-! Masked local transfer compared with an ambient displacement.
For the upper bound each historical condition may use its own local
masked matrix. All conditions are recovered together at the origin. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Finset Transfer Pencil
variable {m : ℕ} {K F I J : Type} [Field K] [Field F]
  {G S : Finset (Fin m)} {C X V : Matrix (Line m) (Line m) K}
  {L : Matrix I (Line m) K} {R : Matrix (Line m) J K}

def blocked (G : Finset (Fin m)) (C : Matrix (Line m) (Line m) K) := proj K G * C * proj K G

theorem scales_mask (G : Finset (Fin m)) (x : Fin m → K) :
    scales (masked (boolSet G) x) = proj K G * scales x := by
  ext i j
  rw [proj_mul]
  by_cases h : i = j
  · subst j; simp [scales,masked,boolSet]
  · simp [scales,h]

theorem scales_mask_fix (G : Finset (Fin m)) (x : Fin m → K) :
    proj K G * scales x * proj K G = proj K G * scales x := by
  ext i j
  rw [mul_proj,proj_mul]
  by_cases h : i = j
  · subst j; split <;> rfl
  · simp [scales,h]

theorem blocked_map (G : Finset (Fin m)) (C : Matrix (Line m) (Line m) K) (f : K →+* F) :
    (blocked G C).map f = blocked G (C.map f) := by
  rw [blocked,blocked,Matrix.map_mul,Matrix.map_mul,proj_map]

theorem masked_resolve (h : Resolves (blocked G C) X V)
    (hx : proj K G * X * proj K G = proj K G * X) :
    Resolves C (proj K G * X) (proj K G * V) := by
  let P := proj K G
  change Resolves (P*C*P) X V at h
  change P*X*P = P*X at hx
  have h₁ := congrArg (P * ·) h.left
  have h₂ := congrArg (P * ·) h.right
  simp only [Matrix.mul_add,← Matrix.mul_assoc,hx] at h₁ h₂
  have hp : P*V*P = P*V := by
    have hh := congrArg (· * P) h₂
    rw [Matrix.add_mul,hx,Matrix.mul_assoc (P*V*P*C*P),Matrix.mul_assoc (P*V*P*C),
      ← Matrix.mul_assoc P X P,hx,← Matrix.mul_assoc] at hh
    exact hh.symm.trans h₂
  rw [hp] at h₂
  constructor
  · simpa only [P,← Matrix.mul_assoc] using h₁
  · simpa only [P,← Matrix.mul_assoc] using h₂

theorem Passive.block (h : Passive L C R G) (hl : L * proj K G = L)
    (S : Finset (Fin m)) : Passive L (blocked G C) R S := by
  intro F _ f x M _ hr
  rw [blocked_map] at hr
  have hv := masked_resolve hr (scales_mask_fix G x)
  rw [← scales_mask] at hv
  have hx : Within G (masked (boolSet G) x) := by
    intro i hi
    simp [masked,boolSet,hi]
  have hh := h _ f _ _ hx hv
  have ht := congrArg (fun A => Matrix.map A f) hl
  rw [Matrix.map_mul,proj_map] at ht
  rwa [← Matrix.mul_assoc,ht] at hh

theorem Passive.vanish (h : Passive L C R S) :
    let f := liftHom m K
    L.map f * res (C.map f) (displacement (boolSet S) 0) * R.map f = 0 := by
  have hq := of_regular (displacement_regular C (boolSet S) 0)
  rw [disp_zero] at hq
  rw [disp_zero]
  exact h _ _ _ _ (by intro i hi; simp [generic,boolSet,hi]) hq

end Rank2.Large
