import Rank2.Forest.RebuildKit
import Rank2.OnlineFast.Separate

/-! A fixed executable choice for both services needed by a refresh.
Only the alphabet length, the problem size and one radix are required. -/
set_option autoImplicit false
namespace Rank2.UniformForest.Activation
open Forest Fast Online OnlineFast Polynomial
variable {k d m c : ℕ} {ε : ℝ}

noncomputable def recipe (d m k : ℕ) : Rebuild.Kit d m :=
  ⟨avoidRows k d (m*4) 2, fun n => OnlineFast.separate k d (m*2) n⟩

def Ready (k : ℕ) (ε : ℝ) :=
  ∃ (a : ℕ) (D : ℝ) (P Q : ℕ[X]), 0 < D ∧
    ∀ m d : ℕ, a*width m ≤ d → ∃ t : ℕ,
      Rebuild.Valid (recipe d m k) t P Q ∧ (t:ℝ) ≤ D*(width m:ℝ)^(1+ε)

theorem available (h : Radix k ε) : Ready k ε := by
  have he := h.pos
  let a := 2*k+allowance 2
  let b := 2*k+allowance 1
  obtain ⟨D,P,hd,ha⟩ := avoidance 2 h
  obtain ⟨E,Q,hE,hb⟩ := separation h
  let T := (D+E)*(4:ℝ)^(1+ε)
  have ht : 0 < T := by unfold T; positivity
  refine ⟨(a+b)*4,T+1,P,Q,by positivity,?_⟩
  intro m d h
  have hl : a*width (m*4) ≤ d :=
    (Nat.mul_le_mul (Nat.le_add_right a b)
      (show width (m*4) ≤ 4*width m by unfold width;omega)).trans (by rwa [←mul_assoc])
  have hr : b*width (m*2) ≤ d :=
    (Nat.mul_le_mul (Nat.le_add_left b a)
      (show width (m*2) ≤ 4*width m by unfold width;omega)).trans (by rwa [←mul_assoc])
  obtain ⟨u,hq,hu⟩ := ha d _ hl
  choose v hr' hv using fun n => hb d _ n hr
  let t := ⌈T*(width m:ℝ)^(1+ε)⌉₊
  have hc : u ≤ t := by
    apply (Nat.cast_le (α := ℝ)).mp
    refine le_trans ?_ (Nat.le_ceil _)
    apply hu.trans
    unfold T
    rw [mul_assoc,←Real.mul_rpow (by positivity) (by positivity)]
    have hn : (width (m*4):ℝ) ≤ 4*width m := by
      exact_mod_cast (show width (m*4) ≤ 4*width m by unfold width;omega)
    gcongr
    linarith
  have hs (n) : v n ≤ t*width n := by
    let y := T*(width m:ℝ)^(1+ε)
    have h₁ : (v n:ℝ) ≤ y*width n := by
      apply (hv n).trans
      unfold y T
      rw [mul_assoc (D+E),←Real.mul_rpow (by positivity) (by positivity)]
      have hn : (width (m*2):ℝ) ≤ 4*width m := by
        exact_mod_cast (show width (m*2) ≤ 4*width m by unfold width;omega)
      gcongr
      linarith
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul]
    exact h₁.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _))
  have hw : (t:ℝ) ≤ (T+1)*(width m:ℝ)^(1+ε) := by
    have hn := Real.one_le_rpow (show (1:ℝ) ≤ width m by
      exact_mod_cast (show 1 ≤ width m by unfold width;omega)) (show 0 ≤ 1+ε by positivity)
    have hu : (t:ℝ) < T*(width m:ℝ)^(1+ε)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  refine ⟨t,⟨?_,?_⟩,hw⟩
  · intro K _ _ g b h z A hz hh
    obtain ⟨x,hx,hy,hz'⟩ := hq K g b h z A hz hh
    exact ⟨x,hx.weaken hc le_rfl,hy,hz'⟩
  · intro n K _ _ g b h z A hz hh
    obtain ⟨x,hx,hy,hz'⟩ := hr' n K g b h z A hz hh
    exact ⟨x,hx.weaken (hs n) le_rfl,hy,hz'⟩

end Rank2.UniformForest.Activation

