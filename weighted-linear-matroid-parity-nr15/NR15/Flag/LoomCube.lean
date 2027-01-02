import NR15.Matrix.Tiles
import NR53.Digits

/-! A runtime-variable inner dimension suffices to choose the block
size for the single-pass static product. The two outer dimensions
are arbitrary, including zero. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Loom
open NR53 Finset
variable {F : Type} [Field F] [DecidableEq F]
  {X Y : Type} {ι : Type*} {δ : ℝ}
  {u v m n d i j k b w l t a c h : ℕ}
  {T V : ι → ℝ}

open NR15.Root.Bands (Tiles count)
open OAI.LinearAlgebra.MatrixExponent.Rectangle (U benchmark)

def factor (δ : ℝ) (k : ℕ) := ((k+1:ℕ):ℝ) ^ ((1:ℝ)/4 + δ)

def cube (δ : ℝ) (k : ℕ) := 3 * ((k+1:ℕ):ℝ)^2 * factor δ k

def bill (δ : ℝ) (n m k : ℕ) :=
  3 * (((n+(k+1))*(m+(k+1)):ℕ):ℝ) * factor δ k

theorem factor_one (e : 0 < δ) (k : ℕ) : 1 ≤ factor δ k :=
  Real.one_le_rpow (by simp) (by positivity)

theorem cube_cap (δ : ℝ) (k : ℕ) : ((k+1:ℕ):ℝ) ^ (U 1 1 1 + δ) ≤ cube δ k := by
  have q : U 1 1 1 = 2 + 1/4 := by norm_num [U,benchmark,max_def]
  rw [q,add_assoc,Real.rpow_add (by positivity),Real.rpow_two,cube,factor]
  gcongr
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

theorem cube_log (e : 0 < δ) (k : ℕ) :
    (logFactor (k+1):ℝ) ≤ cube δ k := by
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (factor_one e k))
  norm_cast
  have h : logFactor (k+1) ≤ k+1+2 := Nat.log_le_self _ _
  nlinarith

theorem cube_tiles (e : 0 < δ) (n m k : ι → ℕ) :
    Tiles (fun i => k i+1) n m k (fun i => k i+1) (fun i => k i+1)
      (fun _ => 1) (fun _ => 1) (fun _ => 1) (cube δ ∘ k)
      (fun i => bill δ (n i) (m i) (k i)) 1 δ := by
  refine ⟨e,fun i => Nat.succ_pos _,fun i => Nat.succ_pos _,fun i => Nat.succ_pos _,
    ⟨by simp,by simp,by simp⟩,⟨by simp,by simp,by simp⟩,⟨by simp,by simp,by simp⟩,
    fun _ => cube_cap ..,fun _ => cube_log e _,?_⟩
  intro i
  let q := k i+1
  have h (a : ℕ) : count a q * q ≤ a+q := by
    rw [count,Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self a q) q
  have w := Nat.mul_le_mul (h (n i)) (h (m i))
  simp only [q] at w
  have w' := (Nat.cast_le (α:=ℝ)).mpr w
  push_cast at w'
  simp only [Function.comp_apply,bill,cube]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right w' (show 0 ≤ factor δ (k i) by unfold factor; positivity)]

end NR15.Flag.Loom
