import FastLDMI.Odd.Solve
import FastLDMI.MM.Main

/-!
# A common price per entry for the recursion

Here N bounds d+2, u bounds its fourth root, and p is unrestricted.
All transcendental operations in this file occur only in the analysis.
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

def elimRate (D₁ ε : ℝ) (N u : ℕ) := TimeSplit.factor D₁ ε N*u
def mapRate (C ε : ℝ) (N u : ℕ) := TimeSplit.fee C ε N*u

theorem eliminate_cost (h : Performance s (9/4+ε) D₁) (e : 0 ≤ ε)
    (K : Type) [Field K] (f : d+1 ≤ N) (w : N ≤ u^4) :
    elimCost s K d ≤ elimRate D₁ ε N u * (d+1)^2 := by
  have h' : 0 < ((d+1:ℕ):ℝ) := by positivity
  have qt : ((d+1:ℕ):ℝ)^(1/4:ℝ) ≤ u := by
    simpa only [Nat.cast_ofNat] using TimeSplit.fraction (by decide) (f.trans w)
  have c : D₁ * ((d+1:ℕ):ℝ)^ε ≤ (TimeSplit.factor D₁ ε N : ℝ) :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow h'.le (Nat.cast_le.mpr f) e) h.pos.le).trans (Nat.le_ceil _)
  have z := h.bound K d d
  rw [max_self] at z
  apply (Nat.cast_le (α:=ℝ)).mp
  refine z.trans ?_
  unfold elimRate
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
  calc
    _ = D₁ * ((d+1:ℕ):ℝ)^ε * ((d+1:ℕ):ℝ)^(1/4:ℝ) * ((d+1:ℕ):ℝ)^2 := by
      rw [show (9:ℝ)/4+ε = ε+1/4+2 by ring, Real.rpow_add h',Real.rpow_add h',
        Real.rpow_two]
      ring
    _ ≤ _ := by have := h.pos; gcongr

theorem area_pos (d p : ℕ) : 0 < area d p := by unfold area; positivity

theorem area_square (d p : ℕ) : (d+1)^2 ≤ area d p := by
  rw [sq,area]; gcongr; omega

theorem area_le (h : m ≤ d) (w : r ≤ p) : area m r ≤ area d p := by
  unfold area; gcongr

theorem area_elim (h : Realizes gk ε S T D₁ C) (K : Type) [Field K]
    (f : d+2 ≤ N) (w : N ≤ u^4) (p : ℕ) :
    elimCost gk.wide K d ≤ elimRate D₁ ε N u * area d p :=
  (eliminate_cost h.schur h.positive.le K (by omega) w).trans
    (Nat.mul_le_mul_left _ (area_square ..))

open TimeSplit in
theorem rectCost (h : Bank.Performance bank ε C) (e : 0 ≤ ε) (K : Type) [Field K]
    (pos : 0 < d) (r : m ≤ d) (f : d ≤ N) (w : N ≤ u^4) (p : ℕ) :
    time bank K p m d ≤ mapRate C ε N u * area d p := by
  have cv := f.trans w
  have pu : 0 < u := by by_contra! y; simp [show u = 0 by omega] at cv; omega
  have bound : Bank.roof d m ε ≤ (d:ℝ)^ε * d * ((d*u : ℕ):ℝ) := by
    push_cast
    exact roof_wide pos cv r _
  have t : TimeSplit.width m d = d := by unfold TimeSplit.width; omega
  have c : time bank K p m d ≤ fee C ε N * (p+d) * (d*u) := by
    refine estimate_with K (Nat.le_add_right _ _) (by rw [t]; omega)
      (by rw [t]; exact Nat.le_mul_of_pos_right _ pu) ?_
    rw [t]
    exact tile_cost h e pos f r le_rfl K bound
  apply c.trans
  rw [show fee C ε N * (p+d) * (d*u) = mapRate C ε N u*((p+d)*d) by unfold mapRate; ring]
  unfold area
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))

end
end FastLDMI.Odd
