import Rank2.RightBasis.Repeat
import Rank2.UniformElim.Speed
import Rank2.UniformMM.Effective
import Rank2.InputLength

/-! The height budget needs no multiplication by the number of tests.
We pay for the generation of every elimination schedule. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.RightBasis
open Pencil Run UniformMM Polynomial
variable {n p m b k C : ℕ} {B : Config} {D s : ℝ}

theorem peak_polynomial (C : ℕ) : ∃ P : ℕ[X], ∀ n p m : ℕ, ∀ a : Data n p m ℚ,
    groupPeak C n p (inputLength a) ≤ P.eval (inputLength a) := by
  let L (z : ℕ × ℕ) := z.2
  let T := {z : ℕ × ℕ // z.1 ≤ z.2}
  let U : T → ℕ := fun z => L z.val
  have hu : Poly U U := Poly.basic fun _ => le_rfl
  have hd : Poly U (fun z : T => z.val.1) := Poly.basic fun z => z.property
  have hN := (Poly.const U 4).mul ((Poly.const U 2).mul (hd.add (Poly.const U 1)))
  have hF := ((Poly.const U 4).mul hu).add (Poly.const U 7)
  obtain ⟨P,hP⟩ := hF.add (hN.gauss hF ((Poly.const U C).mul hN))
  refine ⟨P,fun n p m a => ?_⟩
  have hh := entries_card (base a)
  rw [Fintype.card_fin,Fintype.card_fin] at hh
  have hv : n*p ≤ inputLength a := by unfold inputLength; omega
  exact hP ⟨(n*p,inputLength a),hv⟩


def scale (D s : ℝ) := (D+266)*2^s

theorem scale_pos (hD : 0 < D) (s : ℝ) : 0 < scale D s := by
  unfold scale
  positivity

theorem block_bound (hD : 0 < D) (hs : 2 ≤ s) (n p : ℕ) :
    (blockFee D s n p:ℝ) ≤ scale D s*(boundDim n p:ℝ)^s := by
  let N := groupCap n p
  let L := 14 + groupCost n p + reorderCost n p + (3+N*retainCost N)
  have hN : 1 ≤ N := by unfold N groupCap boundDim;omega
  have hL : L ≤ 200*N^2 := by
    unfold L groupCost reorderCost retainCost fieldCost N groupCap boundDim
    generalize n*p = x
    ring_nf
    omega
  have hl : (L:ℝ) ≤ 200*(N:ℝ)^s := by
    have h : (L:ℝ) ≤ 200*(N:ℝ)^2 := by exact_mod_cast hL
    rw [← Real.rpow_natCast] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hN) (by norm_num;exact hs)) (by norm_num))
  have he : blockFee D s n p = ⌊(D+66)*(N:ℝ)^s⌋₊ + L := by
    dsimp only [blockFee,groupFee,L,N]
    omega
  have hf := Nat.floor_le (show 0 ≤ (D+66)*(N:ℝ)^s by positivity)
  rw [he,Nat.cast_add]
  apply (add_le_add hf hl).trans
  unfold scale N groupCap
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by positivity) (by positivity)]
  exact le_of_eq (by ring)

theorem total_bound (hD : 0 < D) (hs : 2 ≤ s) {l : ℕ}
    (hl : l*boundDim n p ≤ m+boundDim n p) :
    ((l*blockFee D s n p+5:ℕ):ℝ) ≤
      scale D s * ((m+boundDim n p:ℕ):ℝ) * (boundDim n p:ℝ)^(s-1) + 5 := by
  let Q := boundDim n p
  have hQ : 0 < (Q:ℝ) := by exact_mod_cast (Nat.succ_pos (n*p))
  have ht : (l:ℝ)*Q ≤ ((m+Q:ℕ):ℝ) := by exact_mod_cast hl
  have hx : (Q:ℝ)^s = Q*(Q:ℝ)^(s-1) := by
    calc
      _ = (Q:ℝ)^(1+(s-1)) := by rw [show (1:ℝ)+(s-1) = s by ring]
      _ = _ := by rw [Real.rpow_add hQ,Real.rpow_one]
  rw [Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul]
  apply add_le_add_left
  apply (mul_le_mul_of_nonneg_left (block_bound hD hs n p) (Nat.cast_nonneg l)).trans
  rw [show (boundDim n p:ℝ)^s = Q*(Q:ℝ)^(s-1) from hx]
  have hw := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (scale_pos hD s).le)
    (Real.rpow_nonneg hQ.le (s-1))
  apply le_trans _ hw
  exact le_of_eq (by ring)

end Rank2.RightBasis

