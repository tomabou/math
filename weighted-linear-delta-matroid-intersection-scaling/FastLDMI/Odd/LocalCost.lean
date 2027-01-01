import FastLDMI.Odd.Chain

/-!
# Reducing chain charges to either the number of axes or the common support size
-/

namespace FastLDMI.Odd
open Matrix Finset LDMI Polar MM MM.Schur
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {d p m r n : ℕ}
  {A B : Sq K d} {R J : Finset (Fin d)} {z w f t : Fin d → K}
  {a b c : K} {D : Flags d} {i j k : Fin d}
variable {P : Problem K d p} {q : Fin (p+1)} {s : Seed} {bank : Bank}
   {X : Solutions K d p} {g : Fin m → Fin d}

variable {u N : ℕ} {gk : Kernels} {ε S T D₁ C : ℝ}
open Scaling

def layer (B C ε : ℝ) (N : ℕ) :=
  (100000 + 200*TimeSplit.factor B ε N + 4*TimeSplit.fee C ε N)*(bits N+1)

theorem bits_mono (h : m ≤ N) : bits m ≤ bits N := by
  by_cases y : 0 < m
  · exact le_of_not_gt (fun a => (bits_cover N).not_ge (((bits_test y _).mpr a).trans h))
  · rw [show m = 0 by omega]
    exact bits_pos _

theorem price_layer (a : 0 < u) (b : m ≤ N) (p : ℕ) :
    price D₁ C ε N u m p ≤ layer D₁ C ε N * (u * area m p) := by
  have z : rate D₁ C ε N u ≤
      (100000+200*TimeSplit.factor D₁ ε N + 4*TimeSplit.fee C ε N)*u := by
    unfold rate elimRate mapRate
    nlinarith
  unfold price
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul z (Nat.add_le_add_right (bits_mono b) 1))).trans
  unfold layer
  exact le_of_eq (by ring)

theorem common_area {M : ℕ} (a : u ≤ M) (b : u ≤ N) (c : m+2 ≤ N) (k : p ≤ N) :
    u*area m p ≤ 2*N*(p+1+M*m) := by
  have e := Nat.mul_le_mul (show m+p+2 ≤ 2*N by omega) (Nat.mul_le_mul_right m a)
  have f := Nat.mul_le_mul_right (p+1) b
  unfold area
  nlinarith

theorem ordinary_area (c : m+2 ≤ N) (k : p ≤ N) :
    area m p ≤ 2*N*(p+1+m) := by
  unfold area
  exact Nat.mul_le_mul (by omega) (by omega)

theorem fixed_area (c : m+2 ≤ N) (k : p ≤ N) (w : d ≤ N) :
    1+shrinkCost m p+1+1+1+rowsCost m p 5+1+rowsCost d m 6+1+rowsCost d m 8+
      1+1+1+rowsCost p d 28 ≤ 512*N*(p+1+m) := by
  have y := (shrink_le m p).trans (Nat.mul_le_mul_left _ (ordinary_area c k))
  unfold rowsCost loopCost
  nlinarith

theorem chainCost_le {z : ℕ} (mpos : 0 < u) (k : p ≤ N) (c : m+2 ≤ N) (w : d ≤ N)
    (a : p+1+m ≤ z) (b : u*area m p ≤ 2*N*z)
    (f : TimeSplit.time gk.menu K d m p ≤ TimeSplit.fee C ε N*N*z) :
    chainCost gk K D₁ C ε N u d m p ≤
      (512+2*layer D₁ C ε N+2*TimeSplit.fee C ε N)*N*z := by
  have r := (price_layer (D₁:=D₁) (C:=C) (ε:=ε) mpos (show m ≤ N by omega) p).trans
    (Nat.mul_le_mul_left _ b)
  have e := (fixed_area c k w).trans (Nat.mul_le_mul_left _ a)
  unfold chainCost outputCost
  nlinarith

end
end FastLDMI.Odd
