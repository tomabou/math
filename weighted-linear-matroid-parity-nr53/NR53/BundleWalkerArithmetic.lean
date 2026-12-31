import NR53.BundleActionStep
import NR53.BundleReachScale

/-! Combine the two independent potential accounts at a common scale, including all control costs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel

def speed (c : w.ScanEnv) := c.rate + (c.J+2)
def Place.reserve (u : c.Place) := u.treeCost + u.credit*c.stride
def allowance (β t m l : ℕ) := t + 24*(m+l)*(β+1)

theorem one_charge {d D J a A b x z G u v y : ℕ}
    (ra : 0 < C) (rb : 0 < D) (ca : C ≤ K) (cb : D ≤ K)
    (r₀ : 0 < r) (h : d ≤ r) (f : e ≤ 2*m+7) (g : u ≤ v+e)
    (p : x + C*A ≤ C*((t+2+8*(m+1)*(b+1))*r+a))
    (q : z + D*(y*d) ≤ D*((u+2)*d + (J+2)))
    (s : G ≤ x+z+K) :
    G + K*(A+y*d) ≤ K*(allowance b t m 1*(r+(J+2))+(a+v*d)) := by
  have p' := Bundle.rescale ra p ca
  have q' := Bundle.rescale rb q cb
  have b₀ : (u+2)*d ≤ v*d + (e+2)*r := by
    have j := Nat.mul_le_mul_right d (show u+2 ≤ v+(e+2) by omega)
    rw [Nat.add_mul v] at j
    exact j.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _)
  let l := (m+1)*(b+1)
  have l₀ : m+1 ≤ l := Nat.le_mul_of_pos_right _ (by omega)
  have t₀ : t+2+8*(m+1)*(b+1)+(e+2)+1 ≤ allowance b t m 1 := by
    unfold allowance
    rw [Nat.mul_assoc 24,Nat.mul_assoc 8]
    unfold l at l₀
    omega
  have j₀ := Nat.mul_le_mul_right r t₀
  rw [Nat.add_mul _ 1,one_mul,Nat.add_mul _ (e+2)] at j₀
  have j₁ := Nat.le_mul_of_pos_right (J+2) (show 0 < allowance b t m 1 by omega)
  have c₀ : (t+2+8*(m+1)*(b+1))*r+a + ((u+2)*d + (J+2)) + 1 ≤
      allowance b t m 1*(r+(J+2)) + (a+v*d) := by
    rw [Nat.mul_add (allowance ..),Nat.mul_comm (allowance ..) (J+2)]
    omega
  apply le_trans _ (Nat.mul_le_mul_left K c₀)
  rw [Nat.mul_add K A,Nat.mul_add K _ 1,Nat.mul_one,Nat.mul_add K]
  omega

end NR53.Front.Look.ScanEnv
