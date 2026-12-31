import Rank2.Forest.ExpandCode
import Rank2.Forest.Shaped

/-! Uniform activation programs. The common factor in the work is
nearly linear in m, independent of the eventual number of pivots. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Rebuild
open Fast Run Polynomial

variable {m d n t : ℕ} {ε : ℝ} {P Q : ℕ[X]}

structure Kit (d m : ℕ) where
  avoid : Avoid d (m*4) 2
  apart : ∀ n, Separate d (m*2) n

structure Valid (G : Kit d m) (t : ℕ) (P Q : ℕ[X]) : Prop where
  avoid : Avoids G.avoid t P
  apart : ∀ n, Separates (G.apart n) (t*width n) Q

def Ready (ε : ℝ) :=
  ∃ (a : ℕ) (D : ℝ) (P Q : ℕ[X]), 0 < D ∧
    ∀ m d : ℕ, a*width m ≤ d → ∃ (G : Kit d m) (t : ℕ),
      Valid G t P Q ∧ (t:ℝ) ≤ D*(width m:ℝ)^(1+ε)

theorem supply (he : 0 < ε) (ha : AvoidSpeed 2 ε) (hb : SeparateSpeed ε) :
    Ready ε := by
  obtain ⟨a,D,P,hd,ha⟩ := ha
  obtain ⟨b,E,Q,hE,hb⟩ := hb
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
  obtain ⟨q,u,hq,hu⟩ := ha d _ hl
  choose r v hr' hv using fun n => hb d _ n hr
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
  refine ⟨⟨q,r⟩,t,⟨?_,?_⟩,hw⟩
  · intro K _ _ g b h z A hz hh
    obtain ⟨x,hx,hy,hz'⟩ := hq K g b h z A hz hh
    exact ⟨x,hx.weaken hc le_rfl,hy,hz'⟩
  · intro n K _ _ g b h z A hz hh
    obtain ⟨x,hx,hy,hz'⟩ := hr' n K g b h z A hz hh
    exact ⟨x,hx.weaken (hs n) le_rfl,hy,hz'⟩

end Rank2.Forest.Rebuild
