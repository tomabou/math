import FastLDMI.Global.Finder.Board
import FastLDMI.Platter.Program

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Platter
open Global Global.Finder
noncomputable section
variable {K : Type} [Field K]
    {N M R γ b c t n f : ℕ} {ε : ℝ}

namespace Grid
open MM MM.Schur Pulse
variable {w : ℕ} {p : MM.Bank} {q : Arithmetic ε} [DecidableEq K]

def invert (q : Arithmetic ε) (N : ℕ) :=
  1+⌈(q.schur * (2:ℝ)^(9/4+ε))*(N:ℝ)^ε⌉₊

theorem invert_ok (q : Arithmetic ε) : Series (invert q) ε :=
  (Series.ceiling (mul_nonneg q.valid.schur.pos.le (by positivity)) q.valid.positive.le).initial _

theorem Eligible.power (d : Eligible N b w) : (b:ℝ)^(9/4:ℝ) ≤ (N:ℝ)*b*w := by
  have y : 1 ≤ (b:ℝ) := by exact_mod_cast (show 1 ≤ b from d.positive)
  apply (Real.rpow_le_rpow_of_exponent_le y (show (9/4:ℝ) ≤ 5/2 by norm_num)).trans
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0),
    ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num
  calc
    (b:ℝ)^5 = (b:ℝ)^2*b*b^2 := by ring
    _ ≤ ((N:ℝ)*w^2)*N*b^2 := by
      gcongr ?_ * ?_ * _
      · exact_mod_cast d.scale
      · exact_mod_cast d.fits
    _ = _ := by ring

theorem Eligible.inverseCost (d : Eligible N b w) (q : Arithmetic ε) :
    1 + budget q.kernels.wide K b b (Schur.depth b b) ≤ invert q N * N * b * w := by
  have t := q.valid.schur.bound K b b
  rw [max_self] at t
  have s := q.valid.positive
  have j := q.valid.schur.pos
  have l : (b:ℝ)+1 ≤ 2*b := by linarith [show 1 ≤ (b:ℝ) by exact_mod_cast (show 1 ≤ b from d.positive)]
  let C := q.schur * (2:ℝ)^(9/4+ε)
  have z : budget q.kernels.wide K b b (Schur.depth b b) ≤ ⌈C*(N:ℝ)^ε⌉₊ * N * b * w := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    push_cast
    apply t.trans
    push_cast
    calc
      _ ≤ q.schur * (2*(b:ℝ))^(9/4+ε) := by gcongr
      _ = C*(b:ℝ)^ε*(b:ℝ)^(9/4:ℝ) := by
        rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _),
          Real.rpow_add (show 0 < (b:ℝ) by exact_mod_cast d.positive)]
        unfold C
        ring
      _ ≤ ⌈C*(N:ℝ)^ε⌉₊ * ((N:ℝ)*b*w) := by
        refine mul_le_mul ?_ d.power (by positivity) (by positivity)
        exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
          (Nat.cast_le.mpr d.fits) s.le) (by unfold C; positivity)).trans (Nat.le_ceil _)
      _ = _ := by ring
  unfold invert
  rw [add_mul,add_mul,add_mul]
  exact Nat.add_le_add (by have := d.pos; have := d.positive; have := d.width; change 0 < 1*N*b*w; positivity) z

theorem undo {A G : Sq K b} (f : Free A univ) (p : Profile A G) : G*A = 1 := by
  have h : A*G*A = A := (sub_eq_zero.mp p.done).symm
  rw [Matrix.mul_eq_one_comm]
  apply Matrix.ext_of_mulVec_single
  intro i
  obtain ⟨r,z⟩ := f (Pi.single i 1)
  have y : A *ᵥ r = Pi.single i 1 := funext fun k => z _ (mem_univ k)
  rw [← y,mulVec_mulVec,h,one_mulVec]

end Grid

end
end FastLDMI.Platter
