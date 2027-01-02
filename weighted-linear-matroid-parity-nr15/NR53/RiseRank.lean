import NR53.StageFuel

/-! Bound the number of new stack frames on a single axis, even
in the presence of releases on other axes. A strict increase either
joins a new member or moves a new member below its pivot. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Stages.Stage
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]
variable {a b c : Stage I} {p q : I → ℤ} {i j : I}

def groupAt (a : Stage I) (i : I) := a.part (a.pin i)
def belowAt (a : Stage I) (p : I → ℤ) (i : I) :=
  (a.groupAt i).filter (fun j => p j < p (a.pin j))

def rise (a : Stage I) (p : I → ℤ) (i : I) :=
  if a.level i = 2 then
    (Fintype.card I+1)*(a.groupAt i).card + (a.belowAt p i).card
  else 0

theorem rise_le : a.rise p i ≤ (Fintype.card I+1)*Fintype.card I+Fintype.card I := by
  unfold rise
  split
  · exact Nat.add_le_add (Nat.mul_le_mul_left _ (card_le_univ _)) (card_le_univ _)
  · omega

theorem rise_pos (l : a.level i = 2) : 0 < a.rise p i := by
  have e : 0 < (a.groupAt i).card := card_pos.mpr ⟨i,a.origin i⟩
  rw [rise,ite_eq_left l]
  positivity

theorem group_same (m : j ∈ a.groupAt i) : a.level j = a.level i :=
  (a.on_part m).symm.trans (a.common i)

def Stays (a b : Stage I) := ∀ i, a.level i = 2 → b.pin i = a.pin i ∧ b.level i = 2

theorem group_mono (s : Stays a b) (l : b.Joins c) (u : a.level i = 2) :
    a.groupAt i ⊆ c.groupAt i := by
  intro j y
  apply c.member.mpr
  rw [← l.coarser j,← l.coarser i,(s j ((group_same y).trans u)).1,
    (s i u).1,a.member.mp y]

theorem same_pivot (s : Stays a b) (l : b.Joins c) (u : a.level i = 2)
    (m : a.groupAt i = c.groupAt i) (j) (v : j ∈ c.groupAt i) :
    b.pin j = c.pin i := by
  have t (j) (w : j ∈ c.groupAt i) : b.pin j = a.pin i := by
    rw [← m] at w
    rw [(s j ((group_same w).trans u)).1,a.member.mp w]
  have z : c.pin i ∈ a.groupAt i := m.symm ▸ c.center i
  have r := l.reuse _ (c.fixed i) (s _ ((group_same z).trans u)).2
    (fun k e => (t k e).trans (t _ (c.center i)).symm)
  exact (t j v).trans ((t _ (c.center i)).symm.trans r)

/-! Equality in the per-axis bound forces every motion in this
one growing part to be homogeneous with zero shear. -/
section
variable (s : Stays a b) (l : b.Joins c)
  (d : ∀ j, c.level j = 2 → c.pin j ≠ j → q j - q (c.pin j) < p j - p (c.pin j))

include s l d in
theorem rise_progress (u : a.level i = 2) (v : c.level i = 2) :
    a.rise p i ≤ c.rise q i ∧
      (a.rise p i = c.rise q i → ∀ j ∈ c.groupAt i,
        b.pin j = c.pin i ∧ (c.pin j ≠ j → p (c.pin j) ≠ p j)) := by
  rw [rise,rise,ite_eq_left u,ite_eq_left v]
  have z := group_mono s l u
  rcases (card_le_card z).eq_or_lt with e|e
  · have y := eq_of_subset_of_card_le z e.ge
    have r := same_pivot s l u y
    have t (j) (w : j ∈ a.groupAt i) : a.pin j = c.pin j := by
      have a' := r j (z w)
      rw [(s j ((group_same w).trans u)).1] at a'
      exact a'.trans (c.member.mp (z w)).symm
    have g : a.belowAt p i ⊆ c.belowAt q i := by
      intro j w
      obtain ⟨h,b⟩ := mem_filter.mp w
      rw [t j h] at b
      have m := d j ((group_same (z h)).trans v) (fun a => (lt_irrefl _ (a ▸ b)))
      exact mem_filter.mpr ⟨z h,by omega⟩
    rw [e]
    refine ⟨Nat.add_le_add_left (card_le_card g) _,?_⟩
    intro eq j w
    refine ⟨r _ w,fun a o => ?_⟩
    have m := d j ((group_same w).trans v) a
    have b : j ∈ c.belowAt q i := mem_filter.mpr ⟨w,by omega⟩
    rw [← eq_of_subset_of_card_le g (Nat.le_of_eq (Nat.add_left_cancel eq).symm)] at b
    obtain ⟨h,b⟩ := mem_filter.mp b
    rw [t j h,o] at b
    exact lt_irrefl _ b
  · have m := Nat.mul_le_mul_left (Fintype.card I+1) e
    change _ * ((a.groupAt i).card+1) ≤ _ at m
    rw [Nat.mul_add,Nat.mul_one] at m
    have g := card_le_univ (a.belowAt p i)
    exact ⟨by omega,fun h => by omega⟩

end

end NR53.Stages.Stage
