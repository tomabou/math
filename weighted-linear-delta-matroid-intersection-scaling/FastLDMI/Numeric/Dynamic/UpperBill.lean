import FastLDMI.Numeric.Dynamic.UpperCode

/-!
# Local costs of one cap trial

The gain contributes at most twice the smaller of the cap and half
the number of live terminals. This also covers replacements on the
terminal coordinates of a realized pivot.
-/

open Finset LDMI LDMI.Check

namespace FastLDMI.Numeric.Dynamic.Doubling

open Machine Dispatch Scaling

variable {t m : ℕ} {I K X : Type}
    {D : Data (Fin t) I} {W : Views (Fin t) (Fin m) I K X}
    {A : Mat (Axes (Fin t) I) K} {b : I → ℤ}
    {run : Attempt t m X} {B : HeapTree t m} {C : Cache t m X}
    {x y v : X} {q : Cap} {a c fee k g p : ℕ}


def allowance (M : ℕ) (q : Cap) (g k : ℕ) :=
  M*q.root + k + 2*g

def subtotal (M : ℕ) (r : Report) :=
  M*r.units + r.flips

theorem gain_bound {M : ℕ} (size : g ≤ q.goal) (width : 2*g ≤ M^2) :
    2*g ≤ 8*(M*q.root) := by
  rcases Nat.le_total q.root M with h|h
  · calc
      2*g ≤ 2*(2*q.root)^2 := Nat.mul_le_mul_left _ (size.trans q.cover)
      _ = 8*(q.root*q.root) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)
  · have l := Nat.mul_le_mul_left M h
    rw [pow_two] at width
    omega

theorem single (pos : 0 < D.M) (rate : 0 < fee)
    (size : g ≤ q.goal) (width : 2*g ≤ D.M^2)
    {before after : ℕ} (paid : p + after ≤ before + fee*allowance D.M q g k) :
    overhead D q g + p + advance q g + after ≤
      before + 1024*fee*(D.M*q.root+k) := by
  have lo := Nat.mul_pos rate (Nat.mul_pos pos q.pos)
  have h := Nat.mul_le_mul_left fee (gain_bound size width)
  have eq : fee*(8*(D.M*q.root)) = 8*(fee*(D.M*q.root)) := by ring
  rw [eq] at h
  have base := overhead_le D q g
  simp only [allowance,Nat.mul_add,Nat.mul_assoc 1024] at paid ⊢
  omega

theorem combine {M : ℕ} {r : Report} :
    subtotal M (addStep q k g r) = M*q.root+k + subtotal M r := by
  simp only [subtotal,addStep,Nat.mul_add]
  omega

theorem reserved {M : ℕ} {r : Report} :
    M + subtotal M r ≤ upper M r := by
  simp only [subtotal,upper,two_mul,Nat.mul_add,Nat.mul_one]
  omega

theorem wrapper {M a i j : ℕ} {r : Report}
    (pos : 0 < M) (rate : 0 < fee)
    (h : a + j ≤ i + 1024*fee*subtotal M r) :
    4+a+1+j ≤ i + 1024*fee*upper M r := by
  have l := Nat.mul_le_mul_left (1024*fee) (reserved (M:=M) (r:=r))
  have k := Nat.mul_pos rate pos
  rw [Nat.mul_add,Nat.mul_assoc 1024 fee M] at l
  omega

end FastLDMI.Numeric.Dynamic.Doubling
