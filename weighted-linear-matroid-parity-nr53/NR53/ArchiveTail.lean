import NR53.ArchiveLayout
import NR53.RefillData

/-! The two empty-tail properties follow from initialization by a file of pushes and from the final dense transition, including height zero. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Archive
open Finset
variable {F X Y : Type} [Field F] {I : Type*} {T : I → ℝ}
variable {i j k l m n t u b r σ : ℕ}
variable [DecidableEq F]
variable {q : Times} {d : Deltas F} {c e : Region}
  {q₀ : Times} {d₀ : Deltas F} {z : Mem (Data F)} {g : Pile F}
variable {a a' : Rows F} {p : Path F} {v : Entry F} {g₀ g' : Pile F}
  {z' : Mem (Data F)} {θ θ' : Bool}
variable {G G' Z Z' G₀ : Mem (Pile F)} {r₀ : Mem Bool}
variable {w : Plan F} {s : Book F} {r₁ : Mem Bool}
open Phys.Uncut
variable {x y : Cabinet F}
variable {b : Bases F} {l₀ : Paths F} {y₀ : Board F}

def ClearTail (g : Pile F) := ∀ k, g.2.1 ≤ k → g.2.2 k = missing F

theorem ClearTail.blank : ClearTail (blankPile F) := fun _ _ => rfl

theorem ClearTail.add (h : ClearTail g) (i j t : ℕ) (v : F) (d : Data F) :
    ClearTail (g.add t j v d i) := by
  intro k l
  change g.2.1+1 ≤ k at l
  simp only [Pile.add,store,ite_eq_right (show k ≠ g.2.1 by omega),h k (by omega)]

theorem ClearTail.thin (h : ClearTail g) : ClearTail (thinPile g) := by
  intro k l
  change thinFrame (g.2.2 k) = _
  rw [h k l];rfl

theorem fromFile (x : Branched.Refill.File F) (i t : ℕ) :
    ClearTail (x.cell i t).2.2 ∧ (x.cell i t).2.2.2.1 ≤ t := by
  induction t with
  | zero => exact ⟨ClearTail.blank,le_rfl⟩
  | succ t h =>
    rw [Branched.Refill.File.cell,scan]
    simp only [Branched.Refill.File.write]
    split
    · exact ⟨h.1.add _ _ _ _ _,Nat.succ_le_succ h.2⟩
    exact ⟨h.1,h.2.trans (Nat.le_succ _)⟩

theorem file_towers (x : Branched.Refill.File F) (i : ℕ) :
    ClearTail (x.towers i) ∧ (x.towers i).2.1 ≤ x.count := by
  by_cases h : i < x.width
  · rw [Branched.Refill.File.towers,tab_in _ _ h]
    simp only [Branched.Refill.File.line,tab_in _ _ h]
    exact fromFile _ _ _
  simp only [Branched.Refill.File.towers,tab,ite_eq_right h]
  exact ⟨ClearTail.blank,Nat.zero_le _⟩

theorem unused_last (x : Cabinet F) : Unused (length x) (thin (hopBack x)).2 := by
  intro i h
  change thinPile (tab (blankPile F) (length x) (popAt (climb x).2) i) = _
  rw [tab,ite_eq_right h.not_gt];rfl

end NR53.Front.Archive
