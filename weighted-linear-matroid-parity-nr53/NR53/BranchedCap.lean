import NR53.BranchedState
import NR53.StackCut

/-! A bounded threshold query on an arbitrary stored root. The number of rounds depends on the width, including when a closure opens stored parts. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool} {b : Mem ℕ}

namespace Chart
variable (a : Chart A w J S (Ordinary.shift L M) z R P f m g)
include a

theorem tariff_eq (i : ↥S) (v : ℤ) :
    fees R P (axis F (g i)) v ↔ ∃ K T, Augment A J S K T ∧ i.val ∈ S \ T ∧
      v = 2*slack w L J S K T + 4*M := by
  rw [a.tariff]
  apply exists_congr
  intro K
  apply exists_congr
  intro T
  apply and_congr_right
  intro c
  rw [Ordinary.shift_slack c]
  ring_nf

variable [Fintype H]

theorem capped (i : ↥S) :
    CutResult (fees R P (axis F (g i))) (4*M) (verdict (trials z r M) (4*M) i.val.val) := by
  have h := a.pins.marked i
  have u := a.checked M
  have t : trialRow n (trials z r M).1 i.val.val = axis F (g i) := by
    ext k
    simp only [trials,trialRow,plainRow,Ordinary.queryGates]
    rw [rectangle_in _ i.val.isLt (show k.val < z.1.1.1.1.1 by rw [a.length];exact k.isLt)]
    have q : z.1.1.1.2.1 (m (g i)).val = (g i).val := by
      have w := u.root.data.hub (m (g i))
      rw [(a.aux.single _ h).mate.1,a.aux.head _ h] at w
      exact w
    rw [a.pins.slot,q]
    by_cases l : g i = k
    · subst k; simp [axis]
    · rw [ite_eq_right (fun e => l (Fin.ext e)),axis,Pi.single_eq_of_ne (Ne.symm l)]
  have y : evalAt n (trials z r M).1.1.1.2 (g i) = (trials z r M).1.1.2.1 := a.quiet _ h
  have k := u.cut (M:=0) (L:=4*M) (k:=i.val.val) i.val.isLt
    (by rw [t];exact (axis_quote y).1) (by rw [zero_add];exact le_rfl)
  rwa [t] at k

end Chart

end NR53.Branched
