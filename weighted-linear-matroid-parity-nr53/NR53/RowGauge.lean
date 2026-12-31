import NR53.RiseRank

/-! A hot axis earns a fixed number of credits per new row. After the
group has three members, a pivot can change without a new row only
by crossing from the row side to the column side. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Stages.Stage
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]
variable {a b c : Stage I} {p q : I → ℤ} {i j : I}

open Classical
variable {γ : I → Bool}

def marks (γ : I → Bool) (a : Stage I) (i : I) :=
  (a.groupAt i).filter (fun j => γ j = true)

def gauge (γ : I → Bool) (a : Stage I) (p : I → ℤ) (i : I) :=
  if a.level i = 2 then
    1 + 16*(a.marks γ i).card + 4*min (a.groupAt i).card 3 +
      (if γ (a.pin i) then 0 else 2) + (if p i < p (a.pin i) then 1 else 0)
  else 0

theorem gauge_le (i : I) : a.gauge γ p i ≤
    16*(univ.filter (fun j => γ j = true)).card+16 := by
  have h : a.marks γ i ⊆ univ.filter (fun j => γ j = true) :=
    fun j e => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp e).2⟩
  have := card_le_card h
  unfold gauge
  split_ifs <;> omega

theorem gauge_gain (s : Stays a b) (l : b.Joins c)
    (d : ∀ j, c.level j = 2 → c.pin j ≠ j → q j - q (c.pin j) < p j - p (c.pin j))
    (v : c.level i = 2)
    (k : a.level i = 2 → 3 ≤ (a.groupAt i).card → a.marks γ i = c.marks γ i →
      a.pin i = c.pin i ∨ (γ (a.pin i) = true ∧ γ (c.pin i) = false)) :
    a.gauge γ p i ≤ c.gauge γ q i ∧
      (a.gauge γ p i = c.gauge γ q i →
        b.pin i = c.pin i ∧ (c.pin i ≠ i → p (c.pin i) ≠ p i)) := by
  rw [gauge,gauge,ite_eq_left v]
  by_cases u : a.level i = 2
  · rw [ite_eq_left u]
    have t := group_mono s l u
    have w := card_le_card t
    have z : a.marks γ i ⊆ c.marks γ i := filter_subset_filter _ t
    have r := card_le_card z
    by_cases diff : (a.marks γ i).card < (c.marks γ i).card ∨
        min (a.groupAt i).card 3 < min (c.groupAt i).card 3
    · split_ifs <;> omega
    have y : a.pin i = c.pin i ∨ (γ (a.pin i) = true ∧ γ (c.pin i) = false) := by
      by_cases h : 3 ≤ (a.groupAt i).card
      · exact k u h (eq_of_subset_of_card_le z (by omega))
      · left
        exact (s i u).1.symm.trans (same_pivot s l u
          (eq_of_subset_of_card_le t (by omega)) i (c.origin i))
    rcases y with y|⟨y,y'⟩
    · rw [y,(s i u).1,y]
      by_cases e : c.pin i = i
      · simp only [e,ne_eq,not_true_eq_false,lt_self_iff_false,↓reduceIte]
        simp
        omega
      · have := d i v e
        refine ⟨?_,fun h => ⟨rfl,fun _ => ?_⟩⟩ <;> split_ifs at * <;> omega
    · rw [y,y']
      simp only [Bool.false_eq_true,↓reduceIte]
      split_ifs <;> omega
  · rw [ite_eq_right u]
    omega
end NR53.Stages.Stage
