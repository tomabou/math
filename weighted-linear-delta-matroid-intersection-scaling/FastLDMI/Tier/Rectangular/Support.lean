import FastLDMI.Tier.Rectangular.Correct
import FastLDMI.Pulse.Sum

/-! # Support and neighbor lists by one scan -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Tier.Rectangular
open Polar Polar.Frontier Pulse
noncomputable section
variable {I K : Type} [DecidableEq I] [Field K]
    {A B : Matrix I I K} {s t : List I} {r z : I → K}
    {h i j x y : I} {d : K} {a : Axis I} {m n : ℕ}


def indices (a : Axis I) (f : I → Pulse Bool) := do
  let s ← mask a f
  collect a s

theorem indices_val (a : Axis I) (f : I → Pulse Bool) :
    (indices a f).val = a.indices.filter (fun i => (f i).val) := by
  simp [indices,collect_val,mask_val]

theorem indices_time (a : Axis I) {f : I → Pulse Bool} (p : ∀ i, (f i).time ≤ n) :
    (indices a f).time ≤ 8+a.len*(n+31) := by
  rw [indices,bind_time]
  have b := mask_le a p
  have q := collect_le a (mask a f).val
  rw [show n+31 = (n+4)+27 by omega,Nat.mul_add]
  omega

theorem indices_mem (a : Axis I) (f : I → Pulse Bool) (i : I) :
    i ∈ (indices a f).val ↔ (f i).val := by simp [indices_val,a.contains]

theorem indices_nodup (a : Axis I) (f : I → Pulse Bool) :
    (indices a f).val.Nodup := by rw [indices_val]; exact a.nodup.filter _

theorem indices_card [Fintype I] (a : Axis I) (f : I → Pulse Bool) :
    (indices a f).val.length = (univ.filter (fun i => (f i).val)).card := by
  rw [← List.toFinset_card_of_nodup (indices_nodup ..)]
  congr 1; ext; simp [indices_mem]

variable [DecidableEq K]

def nonzero (r : I → K) (i : I) := do
  let u ← read r i
  let z ← fzero u
  test z (fun _ => ref false) (fun _ => ref true)

theorem nonzero_val (r : I → K) (i : I) : (nonzero r i).val ↔ r i ≠ 0 := by
  simp [nonzero,Pulse.read,fzero,test_val]

theorem nonzero_time (r : I → K) (i : I) : (nonzero r i).time ≤ 10 := by
  simp [nonzero,Pulse.read,fzero,test_time]

theorem support (a : Axis I) (r : I → K) : Covers (indices a (nonzero r)).val r :=
  fun _ h => (indices_mem ..).mpr ((nonzero_val ..).mpr h)

def weight [Fintype I] (r : I → K) := (univ.filter (fun i => r i ≠ 0)).card

theorem support_length [Fintype I] (a : Axis I) (r : I → K) :
    (indices a (nonzero r)).val.length = weight r := by
  simp only [indices_card,nonzero_val,weight]

end
end FastLDMI.Tier.Rectangular
