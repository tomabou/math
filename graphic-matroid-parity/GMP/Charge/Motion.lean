import GMP.Charge.Transport

/-!
# Converting one moving batch into the global J3 units
-/

namespace GMP.Charge

open GMP.Panels GMP.Queries GMP.Structures
open GMP.Panels.FrozenChart (batchWidth)
open GMP.Records.Estimate (budget)
open GMP.Records.Middle (threes)
open GMP.Search GMP.Search.Ordered.Input

variable {W E Y : Type} {n m k cap j c r b u p g f d d₀ a₀ : ℕ}
  {F : Thick.Device W E} {sys : Posts.System Tracks.Badge Y}
  {rate : ℕ → ℕ} {K : ℝ}

def motor (c : ℕ) := 2*Delta.fee c+5

theorem Degree.move (cost : Degree sys F rate j) (c n k : ℕ) (pos : 0 < cap) :
    expense F n k cap c ≤ motor c * budget n j * cap * (2*k+1) := by
  have pay := cost.pays n
  have w : Time.width n ≤ budget n j := by omega
  have track : Tracks.cost (Time.width n) ≤ budget n j := by omega
  have thick : F.cost n ≤ budget n j := by omega
  have len := Nat.le_mul_of_pos_left (2*k+1) pos
  have hot : cap*(k+1)+1 ≤ 2*cap*(2*k+1) := by
    have := Nat.mul_le_mul_left cap (show k+1 ≤ 2*k+1 by omega)
    rw [Nat.mul_assoc]
    omega
  have ship := Nat.mul_le_mul_left (Delta.fee c*(2*cap*(2*k+1))) w
  have old := Nat.mul_le_mul_left (2*cap*(2*k+1)) track
  have day := Nat.mul_le_mul thick hot
  have extra := Nat.mul_le_mul (show 1104 ≤ budget n j by omega) len
  simp only [expense,change,Charge.ship,Press.width,Press.turns,ite_true,refresh,motor]
  ring_nf at ship old day extra ⊢
  omega

theorem span (sh : Budget.Shape n m k) (range : Shelf.Mode.Range .third n (2*k+1)) (j : ℕ) :
    (budget n j : ℝ) * Capped.cap n k * (↑(2*k+1:ℕ)) ≤
      3^j * Budget.motion n (2*k+1) j := by
  have major := quota sh range
  have pos := Capped.cap_pos (k:=k) sh.short
  have pos' : (1:ℝ) ≤ Time.cap n (2*k+1) (2/5) := by exact_mod_cast (pos.trans_le major)
  have le : (Capped.cap n k:ℝ) ≤
      (Time.cap n (2*k+1) (2/5):ℝ)^((5:ℝ)/2-1) :=
    (Nat.cast_le.mpr major).trans (Real.self_le_rpow_of_one_le pos' (by norm_num))
  have a := Time.scale_ge_one sh.vertices (by norm_num : (0:ℝ) ≤ 1/64)
  have b := Time.W_nonneg n
  rw [Budget.motion_j3 sh.vertices range.1 range.2,Budget.jMove]
  calc
    _ ≤ (3^j*Time.W n^j)*Capped.cap n k*(↑(2*k+1:ℕ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Bounds.logs sh.vertices j)
        (by positivity)) (by positivity)
    _ = 3^j * (1 * (↑(2*k+1:ℕ):ℝ) * Capped.cap n k * Time.W n^j) := by ring
    _ ≤ _ := by gcongr

theorem Degree.move_real (cost : Degree sys F rate j) (sh : Budget.Shape n m k)
    (range : Shelf.Mode.Range .third n (2*k+1)) (c : ℕ) :
    (expense F n k (Capped.cap n k) c : ℝ) ≤
      (motor c:ℝ)*3^j * Budget.motion n (2*k+1) j := by
  apply (Nat.cast_le.mpr (cost.move c n k (Capped.cap_pos (k:=k) sh.short))).trans
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,mul_assoc,mul_assoc,mul_assoc]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (span sh range j)
    (Nat.cast_nonneg (α:=ℝ) (motor c))

end GMP.Charge
