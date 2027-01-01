import FastLDMI.Global.Finder.RequestRoot
import FastLDMI.Platter.Slope

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Platter
open Global Global.Finder Polar Bundle Arms Arbor Scaling Small
noncomputable section
set_option synthInstance.maxSize 1800
variable {V U K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U]
    {P : Input V K} {L A B : Matrix V V K} {x : Bed V K} {X : Store V K}
    {m : V → V} {h i j : V} {e : U → V} {k : U}
    {Y : Badge.Info V K} {Z : V → Badge.Info V K} {H D : Finset V}
    {u : Record U K} {v : Axis V} {a : Axis U}
    {N M R γ b c t n f : ℕ} {ε : ℝ}
open Numeric.Dispatch Global.Finder.Plate LDMI.Check
variable {w g a₀ : ℕ} {useTies : Bool}

def narrow (useTies : Bool) (N g b : ℕ) :=
  useTies = true ∧ (4*N)^7 < g^40 ∧ b^2 ≤ N*g ∧ b^2*g ≤ N^2

instance (useTies : Bool) (N g b : ℕ) : Decidable (narrow useTies N g b) := by
  unfold narrow
  infer_instance

def large (useTies : Bool) (N g : ℕ) (m : V → V) :=
  (sons univ m).filter fun h => ¬narrow useTies N g (part univ m h).card

theorem coverRoot (N : ℕ) : N ≤ root N ^ 2 := (Nat.lt_succ_sqrt' N).le

namespace narrow
variable (z : narrow useTies N g b)
include z

theorem eligible (a : 0 < b) (s : b ≤ N) (y : g ≤ w^2) :
    Grid.Eligible N b w := by
  have t := Nat.pow_le_pow_left y 40
  rw [← pow_mul] at t
  exact ⟨a,s,(Nat.pow_le_pow_left (show N ≤ 4*N by omega) 7).trans (z.2.1.le.trans t),
    z.2.2.1.trans (Nat.mul_le_mul_left _ y)⟩

theorem fourth : b^4 ≤ N^3 := by
  have s : 0 < g := Nat.pos_of_ne_zero fun v => by
    have := z.2.1
    rw [v,zero_pow (by decide : 40 ≠ 0)] at this
    omega
  apply Nat.le_of_mul_le_mul_left _ s
  calc
    _ = b^2 * (b^2*g) := by ring
    _ ≤ (N*g)*N^2 := Nat.mul_le_mul z.2.2.1 z.2.2.2
    _ = _ := by ring

theorem size : b ≤ root N * root (root N) := by
  apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 4 ≠ 0)).mp
  have y := coverRoot (root N)
  calc
    _ ≤ N^3 := z.fourth
    _ ≤ (root N^2)^3 := Nat.pow_le_pow_left (coverRoot N) _
    _ = root N^4 * root N^2 := by ring
    _ ≤ root N^4 * (root (root N)^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left y _)
    _ = _ := by ring

theorem below : b ≤ cutoff N :=
  z.size.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)))

end narrow

theorem all_large (p : useTies = false ∨ g^40 ≤ (4*N)^7) (m : V → V) :
    large useTies N g m = sons univ m :=
  filter_true_of_mem fun i _ h => p.elim (by simp [h.1]) h.2.1.not_ge

end
end FastLDMI.Platter
