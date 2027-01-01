import FastLDMI.TS2.Volume.Meter

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Volume

open Scaling Rates
variable {V : Type} [Fintype V] {C : Finset V} {N v w a E T b n d m : ℕ}

theorem aggregate (h : m ≤ 1024*(d+1)*(a+1)) (j : a+2 ≤ E) (k : v ≤ w) :
    1000 + 10000*(v+1)*(m+1) +
      (50*(d+1)+500*(a+1)^2+13+12*m+Clock.bill d T m+Moves.fee E m) +
      500*(a+1)^2 ≤ 100000000*block d a w E T := by
  have p : (v+1)*(m+1) ≤ 1025*block d a w E T := by
    simpa only [one_mul] using times (w:=w) (E:=E) (T:=T) (i:=1) (j:=v+1) h (by omega) (by omega)
  have p' : m+1 ≤ 1025*block d a w E T :=
    (Nat.le_mul_of_pos_left _ (by omega)).trans p
  have t : (d+1)*T*m ≤ 1025*block d a w E T := by
    exact (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans (times h le_rfl (by omega))
  have e : E*m ≤ 1025*block d a w E T := by
    apply (Nat.mul_le_mul_left E (Nat.le_succ m)).trans
    simpa only [one_mul] using times (w:=w) (E:=E) (T:=T) (i:=1) (j:=E) h (by omega) (by omega)
  have z := small_units (d:=d) (w:=w) (T:=T) j
  have z₁ := (Nat.le_mul_of_pos_left _ (by omega)).trans z
  have z₂ := (Nat.le_mul_of_pos_right _ (by positivity)).trans z
  rw [Clock.bill,Moves.fee,mul_comm (d+1) 1000,mul_assoc 1000,mul_assoc 1000,
    mul_assoc 5000,mul_assoc 10000]
  omega

theorem total (p : 0 < a) (h : a ≤ 12*N) (j : a+2 ≤ E) (k : v ≤ w) :
    trace N v a E T ≤ full N w a E T := by
  unfold Rates.full
  rw [mul_assoc 100000000, mul_assoc 100000000]
  exact aggregate (small p h) j k

end Volume

end
end FastLDMI.TS2
