import FastLDMI.TimeSplit.PanelCost
import FastLDMI.MM.Compact

/-!
# Interval supports and compacted panels

A zone is a row of the short factor. Its nonzero columns are inside an
interval. Several queries may refer to the same physical coordinate.
A scan tests all s slots of each panel, including padding.
-/

namespace FastLDMI.TimeSplit

open MM MM.Schur Matrix
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n p m b : ℕ} {d : Bank}
open Finset
variable {s k r H : ℕ}
abbrev Zones (k p : ℕ) := Fin k → Flags p
variable {Z : Zones k p}

def Zones.Convex (Z : Zones k p) :=
  ∀ i, ∀ a b c, a ≤ b → b ≤ c → Z i a → Z i c → Z i b

def Zones.Bounded (Z : Zones k p) (s : ℕ) :=
  ∀ j, (mask (fun i => Z i j)).card ≤ s

def Zones.Support (Z : Zones k p) (Y : Rect K k p) :=
  ∀ i j, Y i j ≠ 0 → Z i j

def live (Z : Zones k p) (s g : ℕ) (i : Fin k) (j : Fin s) : Bool :=
  if h : s*g+j.val < p then Z i ⟨s*g+j.val,h⟩ else false

def touch (Z : Zones k p) (s g : ℕ) (i : Fin k) :=
  decide (0 < total (fun j => if live Z s g i j then 1 else (0 : ℕ)))

def touched (Z : Zones k p) (s g : ℕ) := mask (touch Z s g)

/-- Read the two indices and width, multiply and add, check against
the number of columns, branch, fetch the bit and convert to 0 or 1.
The last comparison tests the resulting count against zero. -/
def scan (Z : Zones k p) (s g : ℕ) : Result (Flags k) :=
  tabulate (Bound.given k) fun i =>
    let u := addUp (Bound.given s) fun j =>
      ⟨if live Z s g i j then 1 else (0 : ℕ),1+1+1+1+1+1+1+1+1+1+1+1⟩
    ⟨decide (0 < u.value),u.cost+1+1⟩

def scanCost (k s : ℕ) := loopCost k (loopCost s 12 + 1 + 1)

theorem scan_eq (Z : Zones k p) (s g : ℕ) :
    scan Z s g = ⟨touch Z s g,scanCost k s⟩ := by
  simp only [scan,addUp_uniform,tabulate_uniform]
  rfl

theorem hit_iff {g : ℕ} {i : Fin k} :
    i ∈ touched Z s g ↔ ∃ j : Fin s, ∃ h : s*g+j.val < p, Z i ⟨s*g+j.val,h⟩ := by
  simp only [touched,mask,mem_filter,mem_univ,true_and,touch,decide_eq_true_eq,
    total_eq]
  rw [Finset.sum_pos_iff_of_nonneg]
  · apply exists_congr; intro j
    by_cases h : s*g+j.val < p
    · cases e : Z i ⟨s*g+j.val,h⟩ <;> simp [live,h,e]
    · simp [live,h]
  · exact fun _ _ => Nat.zero_le _

theorem compact_bound (b : Flags k) :
    (compact b).cost ≤ 20*(k+1) + 5*(mask b).card^2 := by
  have e := (gather_spec b (List.finRange k)).2
  rw [List.length_finRange] at e
  have c := (freeze_spec (gather b (List.finRange k)).value).2
  have a := (compact_chosen b).card
  simp only [compact,(freeze_spec _).1] at a
  have h := (compact_chosen b).le
  rw [(compact_chosen b).card] at h
  rw [a] at c
  simp only [compact,e]
  unfold loopCost at c
  nlinarith

end
end FastLDMI.TimeSplit
