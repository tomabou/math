import NR15.Gate.Panel

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j p q r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}
variable {b c : Board} {t : Tape} {m₀ : Mem Bool} {β : Bool}
open Run
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool} {z : ℕ × Mem ℕ}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense

def sheet (N Q : ℕ) (b : Board) : Rows :=
  let p := panel b 0 (extent b)
  ((N,p.1.2),(Q,p.2.2))

def countAt (b : Board) (i : ℕ) (β : Bool) :=
  (region b 0 i β).card

theorem sheet_side (N Q : ℕ) (b : Board) (β : Bool) :
    side (sheet N Q b) β = (spanAt N Q β,(side (panel b 0 (extent b)) β).2) := by
  cases β <;> rfl

theorem padded (N Q : ℕ) (b : Board) : Padded N Q (sheet N Q b) :=
  fun β => by rw [sheet_side]

theorem count_step (b : Board) (lo hi : ℕ) (β : Bool) (l : lo ≤ hi) :
    countAt b lo β + (side (panel b lo hi) β).1 = countAt b hi β := by
  rw [← (displayed ..).card,countAt,countAt]
  have a : region b 0 lo β ∪ region b lo hi β = region b 0 hi β := by
    ext i
    simp only [in_region,mem_union,mem_pane]
    by_cases h : i < lo
    · simp [h,h.not_ge,h.trans_le l]
    simp [h,le_of_not_gt h]
  have u : Disjoint (region b 0 lo β) (region b lo hi β) := by
    refine disjoint_left.mpr fun i h e =>
      ((mem_pane.mp (in_region.mp h).1).2.2.not_ge (mem_pane.mp (in_region.mp e).1).2.1)
  rw [← card_union_of_disjoint u,a]

theorem count_all (b : Board) (β : Bool) : countAt b (extent b) β =
    if β then (rows b).card else (dark (rows b) (hue b)).card := by
  have e : pane (rows b) 0 (extent b) = rows b := by
    ext i
    exact mem_pane.trans ⟨And.left,fun h => ⟨h,Nat.zero_le _,(row.mp h).1⟩⟩
  unfold countAt region
  rw [e]
  cases β <;> simp [dark]

structure Fit (N Q : ℕ) (b : Board) : Prop where
  short : Q ≤ N
  bound : extent b ≤ N
  black : (dark (rows b) (hue b)).card ≤ Q
  sub : sources b ≤ extent b

namespace Fit
variable (h : Fit N Q b)
include h
theorem count (β : Bool) : countAt b (extent b) β ≤ spanAt N Q β := by
  rw [count_all]
  cases β
  · exact h.black
  have v : rows b ⊆ range (extent b) := filter_subset ..
  exact (card_le_card v).trans ((card_range _).le.trans h.bound)

theorem cover : Seen (rows b) (hue b) (sheet N Q b) := by
  intro i x β n
  have u : i ∈ pane (rows b) 0 (extent b) := mem_pane.mpr ⟨x,Nat.zero_le _,(row.mp x).1⟩
  obtain ⟨j,z,r⟩ := panel_seen _ _ _ i u β n
  rw [sheet_side]
  refine ⟨j,z.trans_le ?_,r⟩
  rw [← (displayed ..).card]
  exact h.count β

theorem start (β : Bool) : (side (panel b 0 (sources b)) β).1 ≤ spanAt N Q β := by
  have q := count_step b (sources b) (extent b) β h.sub
  rw [← (displayed ..).card]
  exact (Nat.le_add_right _ _).trans (q.le.trans (h.count _))
end Fit


end NR15.Gate
