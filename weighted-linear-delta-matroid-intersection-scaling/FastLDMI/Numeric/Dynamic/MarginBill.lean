import FastLDMI.Numeric.Dynamic.MarginFrame

/-!
# Combining the clocks of the openings

Every old saved flip is carried once through the partial receipts. Real
flips may also enter the last price repair, so the final observation
potential is scaled by twice the local fee.
-/

namespace FastLDMI.Numeric.Dynamic.Margin

open Dispatch Machine Scaling

variable {n M u R D ρ T L s i p q : ℕ}

variable {I A X Y : Type} [Fintype I] [DecidableEq I]
    {F : Frame I Y X} {W : Tasks A Y X} {a : A} {fee elapsed c d : ℕ}
    {y v : Y} {x : X}

theorem Accum.next (paid : Accum F M L R D ρ fee i y elapsed)
    (move : Extends F.origin (F.bits y) (F.bits v))
    (charge : c + F.stored v ≤ F.stored y +
      fee*(stepFactor D R ρ*(M*root L) + flips (F.bits y) (F.bits v))) :
    Accum F M L R D ρ fee (i+1) v (elapsed + c) := by
  unfold Accum at paid ⊢
  rw [move.additive,Nat.succ_mul (i+1)]
  simp only [Nat.mul_add] at paid charge ⊢
  omega

theorem Accum.finish (paid : Accum F M L R D ρ fee i v elapsed)
    (last : i ≤ bits n) (pos : 0 < M)
    (out : F.result x) (eq : F.saved x = F.bits v)
    (observe : Observation F.old (F.marks x) F.origin (F.bits y) (F.saved x))
    (cap : (candidate F.old F.origin (F.saved x)).card ≤
      limit R D (candidate F.old F.origin (F.bits y)).card)
    (charge : c + F.reserve x ≤ F.stored v +
      fee*(stepFactor D R ρ*(M*root L) + (flips F.origin (F.saved x) + changed F.old (F.marks x)))) :
    Done F n M L R D ρ fee x (elapsed + c) := by
  refine ⟨out,?_⟩
  apply observe.settle (Nat.mul_pos pos (root_pos L)) (count_charge cap observe.paid)
  let b := stepFactor D R ρ*(M*root L)
  have hi : (i+1)*b + b ≤ (bits n + 2) * b := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have add : (i+1)*b + flips F.origin (F.bits v) +
      (b + (flips F.origin (F.saved x) + changed F.old (F.marks x))) ≤
        (bits n + 2)*b + 2*flips F.origin (F.saved x) + changed F.old (F.marks x) := by
    rw [eq]
    omega
  have h := Nat.mul_le_mul_left fee add
  unfold Accum at paid
  rw [Nat.mul_assoc (bits n+2) (stepFactor D R ρ) (M*root L)]
  rw [Nat.mul_add fee] at h
  unfold b at h
  omega

theorem Level.lower (lev : Level R D L i s p) (pos : 0 < R) : 8*L ≤ s := by
  rw [lev.width]
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos pos)

end FastLDMI.Numeric.Dynamic.Margin
