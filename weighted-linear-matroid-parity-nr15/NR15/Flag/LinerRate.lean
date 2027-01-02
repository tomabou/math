import NR15.Flag.LinerEnter
import NR15.Flag.RampPocket
import NR15.Tier.FoldBudget
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Vessel.Liner
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover
open NR53.Branched.Rescan.Period
open Station.Menu Ridge
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type} {T : ι → ℝ}

    {N K J m n t i j k l h o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x} {q q₀ : Fold.Slot x}
    {δ : ℝ} {a b : Mix.Shelf}

variable (z : Chamber.Means δ p K R h S L J l)
local notation "global₀" => (Ridge.globalPrice K R p q)
local notation "cells₀" => (Ridge.rows p q false)


def rate (K R h S : ℕ) (p : Level.Sound N x) (q : Fold.Slot x) :=
  (20*(S*(Ridge.globalPrice K R p q + h*Ridge.rows p q false)) : ℕ)

local notation "rate₀" => (rate K R h S p q)
include z

theorem price (e : n ≤ 20*(S*global₀)) : n ≤ rate₀ :=
  e.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))

theorem piece (e : n ≤ 20*(S*h*cells₀)) : n ≤ rate₀ := by
  rw [Nat.mul_assoc S] at e
  exact e.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)))

theorem count_rows (e : n ≤ 20*cells₀) : n ≤ rate₀ :=
  piece z (e.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ z.top)))

theorem unit : 1 ≤ rate₀ :=
  count_rows z ((rows_pos p q false).trans_le (Nat.le_mul_of_pos_left _ (by decide)))

theorem scans (e : n ≤ 20*(S*K)) : n ≤ rate₀ :=
  price z (e.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    ((Nat.le_mul_of_pos_right _ (rows_pos p q true)).trans (Nat.le_add_right _ _)))))

theorem capped :
    2*(Fold.book x).2.1 ≤ rate₀ := by
  apply scans z
  have u := z.dark.trans z.scale.many
  have w := (local_width z.dims z.dark p q false)
  change cells₀ ≤ K at w
  have y : 0 < K := (rows_pos p q false).trans_le w
  have f := Nat.le_mul_of_pos_left K z.scale.pos
  change 2*(Level.directory x).1 ≤ _
  have g := Fold.cap p
  unfold Level.capacity at g
  omega

variable (size : ∀ c, (Mix.get a c).1 ≤ S*Cloth.width K R c)
    (arm : ∀ c, (Mix.get b c).1 ≤ 2*Ridge.rows p q c)

include size in
theorem seen (c : Bool) : (Mix.get a c).1 ≤ rate₀ := by
  apply scans z
  refine (size c).trans (le_trans ?_ (Nat.le_mul_of_pos_left _ (by decide)))
  apply Nat.mul_le_mul_left
  cases c
  · exact le_rfl
  exact z.scale.many

include arm in
theorem here (c : Bool) : (Mix.get b c).1 ≤ rate₀ := by
  apply count_rows z
  exact (arm c).trans (Nat.mul_le_mul (by decide) (large p q c))

include size arm in
theorem area (c : Bool) : Mix.area a b c ≤ rate₀ := by
  apply price z
  refine (Nat.mul_le_mul (size (!c)) (arm c)).trans ?_
  rw [show S*Cloth.width K R (!c)*(2*Ridge.rows p q c) =
    2*(S*(Cloth.width K R (!c)*Ridge.rows p q c)) by ring]
  refine Nat.mul_le_mul (by decide) (Nat.mul_le_mul_left _ ?_)
  cases c
  · exact Nat.le_add_left _ _
  exact Nat.le_add_right _ _

include size arm in
theorem opposite (c : Bool) : Mix.area b a c ≤ rate₀ := by
  simpa only [Mix.area,Bool.not_not,Nat.mul_comm] using area z size arm (!c)

include arm in
theorem trials :
    Tile.cells (Splice.audience (Fold.book x,q₀.val)) (Mix.get b false) ≤ rate₀ := by
  have hh := z.audience q₀ false
  have r : (Splice.audience (Fold.book x,q₀.val)).1 ≤ S*h + 1 := Nat.succ_le_succ hh
  apply piece z
  have v := z.top
  refine (Nat.mul_le_mul (show (Splice.audience (Fold.book x,q₀.val)).1 ≤ 2*(S*h) by omega)
    (arm false)).trans ?_
  rw [show 2*(S*h)*(2*cells₀) = 4*(S*h*cells₀) by ring]
  exact Nat.mul_le_mul_right _ (by decide)

end NR15.Flag.Aux.Vessel.Liner
