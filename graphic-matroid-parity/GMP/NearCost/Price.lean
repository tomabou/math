import GMP.Charge.Transport
import GMP.Quick.Fund
import GMP.Near.Engine.Charge
import GMP.Near.Contact.Pack
import GMP.Panels.Schedule.Billing

/-!
# Prices for the near range

The common unit includes the ordinary logarithm and the additional
factor of the larger of the two near regimes. The scalar programs
already perform all the work billed here.
-/

namespace GMP.NearCost

open GMP.Panels GMP.Queries GMP.Shell.Meta

def unit (n k j : ℕ) :=
  Time.width n * Near.Engine.multiplier n (2*k+1) j

def daily {W E : Type} (F : Thick.Device W E) (n k cap c C e D : ℕ) :=
  Charge.ship n k cap c + Press.width k cap true * Tracks.cost (Time.width n) +
    F.cost n * Thick.radix n * (cap*(k+1)+1) +
    C*(Time.width n+1)^e * Thick.radix n * (cap*Press.wall k cap true+1) +
    D*(k+1)*(cap+1)^3*(1+10*Time.width n) + 1000*(k+1) + 10000

variable {n m k j c d K C : ℕ}

theorem multiplier_pos (n k j : ℕ) : 0 < Near.Engine.multiplier n (2*k+1) j := by
  unfold Near.Engine.multiplier
  split
  · decide
  · exact pow_pos (Near.Scale.levels_pos _ _) _

theorem width (n k j : ℕ) : Time.width n ≤ unit n k j :=
  Nat.le_mul_of_pos_right _ (multiplier_pos _ _ _)

theorem mono (n k : ℕ) {r j : ℕ} (small : r ≤ j) :
    Near.Engine.multiplier n (2*k+1) r ≤ Near.Engine.multiplier n (2*k+1) j := by
  unfold Near.Engine.multiplier
  split
  · exact le_rfl
  · exact Nat.pow_le_pow_right (Near.Scale.levels_pos _ _) small

variable (sh : Budget.Shape n m k) (lo : Time.scale n Time.cutoff < ((2*k+1 : ℕ) : ℝ))

include sh lo

theorem cap_eq : Capped.cap n k = n/(2*k+1)^2 :=
  (Capped.near sh.vertices (Nat.succ_pos _) lo (Outer.below_sqrt sh.short)).2

theorem size : Time.size n (2*k+1) = Capped.cap n k + 2 :=
  congrArg (· + 2) (cap_eq sh lo).symm

theorem square : Capped.cap n k * (2*k+1)^2 ≤ n := by
  rw [cap_eq sh lo]
  exact Nat.div_mul_le_self _ _

theorem cap_width : 1+Time.width (24*Capped.cap n k) ≤ 12*Time.width n := by
  have sm : Capped.cap n k ≤ n := (cap_eq sh lo).trans_le (Nat.div_le_self ..)
  have w := Time.width_pos sh.vertices
  have top : 2*n ≤ 2^Time.width n := Nat.le_pow_clog (by decide) _
  have high : Time.width (24*Capped.cap n k) ≤ Time.width n + 5 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    omega
  omega

theorem scope (enough : 100 ≤ c) (cuts : K ≤ c*Time.size n (2*k+1))
    (extra : C ≤ c*Time.levels n (2*k+1)^d) :
    Near.Contact.Scope n m (k+2) (numRows n m) (2*k+1) K C c d := by
  refine ⟨sh.vertices,sh.dense,sh.simple,by omega,lo.le,Outer.below_sqrt sh.short,?_,
    sh.bound.trans (Nat.mul_le_mul_right _ (by omega)),cuts,extra⟩
  have pos : 0 < Time.size n (2*k+1) := by rw [size sh lo]; omega
  exact le_trans (by omega : k+2+1 ≤ 100*(2*k+1))
    ((Nat.mul_le_mul_right _ enough).trans (Nat.le_mul_of_pos_right _ (pow_pos pos 41)))

end GMP.NearCost
