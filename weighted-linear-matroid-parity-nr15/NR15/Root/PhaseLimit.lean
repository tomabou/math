import NR15.Root.PhaseHold

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Phase
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

open Vault Port
variable {F : Type} [Field F] [DecidableEq F] {G R h q n m o k j : ℕ}
    {ε : ℝ} {v : View F} {y y' : Answer} {D D' : Factors F}

def viable (R G k : ℕ) : Prop := if G^8 < R then k^6 ≤ R^3*G^8 else k^2 ≤ R

theorem keep_iff : replace R G k ≠ true ↔ viable R G k := by
  by_cases h : G^8 < R <;> simp [replace,viable,early,Short.useLight,h]

theorem viable.le (h : viable R G k) (u : m ≤ k) : viable R G m := by
  unfold viable at *
  split at h <;> simp only [*] <;> exact (Nat.pow_le_pow_left u _).trans h

theorem viable.zero (R G : ℕ) : viable R G 0 := by
  unfold viable
  split <;> simp

theorem viable.early (h : viable R G k) (u : G^8 < R) :
    k^6 ≤ R^3*G^8 := by rwa [viable,ite_eq_left u] at h

theorem viable.other (h : viable R G k) (u : R ≤ G^8) :
    k^2 ≤ R := by rwa [viable,ite_eq_right u.not_gt] at h

theorem width_input (x : Input F) :
    viable x.1.1 x.1.2 (Port.width (outcome x).2.2.1.2) := by
  change viable _ _ (Port.width (chosenTable (inputCheck x)))
  rw [current_width]
  split
  · exact viable.zero ..
  next h => exact keep_iff.mp h

theorem empty (v : View F) (x : Answer) : (via v x x).1 = 0 := by
  have n : between v x x = fun _ => false := by
    ext j
    simp only [between]
    split <;> simp
  rw [via,n]
  have e := Chain.take_lists (listed_below (2*total v)) (fun i => genuine v i && false)
  exact e.2.trans (by simp)

end NR15.Root.Board.Phase
