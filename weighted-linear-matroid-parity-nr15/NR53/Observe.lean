import NR53.Ties

/-! The observation rule of W.2. Every change is to a mark whose old
value differed from membership in the actual current basis. -/
set_option autoImplicit false
namespace NR53
open Finset
variable {F : Type} [Field F] {r p e : ℕ} {A : Mat F r p}
  {D : Prices r e} {B J : Selection p} {I S : Selection r}

def markedCost (c : Fin p → ℤ) (Z : Selection p) :=
  workCost c (fun i => decide (i ∈ Z))

def Observe (B Z Y : Selection p) : Prop :=
  (Y \ Z) ⊆ B ∧ Disjoint (Z \ Y) B

def align (B Z H : Selection p) : Selection p := (Z \ H) ∪ (B ∩ H)

theorem observe_align (B Z H : Selection p) : Observe B Z (align B Z H) := by
  constructor
  · intro i
    simp only [align,mem_sdiff,mem_union,mem_inter]
    tauto
  · apply disjoint_left.mpr
    intro i
    simp only [align,mem_sdiff,mem_union,mem_inter]
    tauto

theorem marked_formula (c : Fin p → ℤ) (Z J : Selection p) :
    cost (markedCost c Z) J = 4*cost c J - 4*(J ∩ Z).card := by
  rw [markedCost,work_formula]
  simp only [cost,mark,decide_eq_true_eq,sum_boole,filter_mem_eq_inter]

variable {c : Fin p → ℤ} {Z Y : Selection p}

theorem mark_difference (c : Fin p → ℤ) (Z Y J : Selection p) :
    cost (markedCost c Y) J - cost (markedCost c Z) J =
      4*((J ∩ (Z \ Y)).card:ℤ) - 4*(J ∩ (Y \ Z)).card := by
  rw [marked_formula,marked_formula]
  have eq (H K : Selection p) :
      (J ∩ (H \ K)).card + (J ∩ H ∩ K).card = (J ∩ H).card := by
    rw [← inter_sdiff_assoc]
    exact card_sdiff_add_card_inter _ _
  have := eq Z Y
  have b := eq Y Z
  rw [inter_right_comm] at b
  omega

theorem Observe.drop (obs : Observe B Z Y) (c : Fin p → ℤ) :
    cost (markedCost c Y) B - cost (markedCost c Z) B = -4*((Y \ Z).card:ℤ) := by
  rw [mark_difference,disjoint_iff_inter_eq_empty.mp obs.2.symm,
    inter_eq_right.mpr obs.1,card_empty]
  omega

theorem Observe.potential (obs : Observe B Z Y) (c : Fin p → ℤ)
    (D : Prices r e) (I : Selection r) :
    NR53.potential (markedCost c Y) D B I =
      NR53.potential (markedCost c Z) D B I - 4*(Y \ Z).card := by
  have := obs.drop c
  unfold NR53.potential
  omega

theorem Observe.slack_difference (obs : Observe B Z Y) (c : Fin p → ℤ)
    (D : Prices r e) (I S : Selection r) (J : Selection p) :
    slack (markedCost c Y) D B I J S =
      slack (markedCost c Z) D B I J S +
        4*(((Y \ Z) \ J).card:ℤ) + 4*((Z \ Y) ∩ J).card := by
  have := obs.drop c
  have h := mark_difference c Z Y J
  have k := card_sdiff_add_card_inter (Y \ Z) J
  rw [inter_comm J (Z \ Y),inter_comm J (Y \ Z)] at h
  unfold slack NR53.potential
  omega

theorem Observe.mono (obs : Observe B Z Y) (c : Fin p → ℤ)
    (D : Prices r e) (I S : Selection r) (J : Selection p) :
    slack (markedCost c Z) D B I J S ≤ slack (markedCost c Y) D B I J S := by
  rw [obs.slack_difference]
  omega

theorem Feasible.observe (h : Feasible A (markedCost c Z) D B I) (obs : Observe B Z Y) :
    Feasible A (markedCost c Y) D B I :=
  ⟨h.basis,h.odd,fun J S sub x => (h.lower _ _ sub x).trans (obs.mono c D I S J)⟩

theorem Observe.no_new_tie (obs : Observe B Z Y)
    (h : Feasible A (markedCost c Z) D B I)
    (t : Tight A (markedCost c Y) D B I J S) : Tight A (markedCost c Z) D B I J S := by
  refine ⟨t.basis,t.sub,?_⟩
  exact le_antisymm ((obs.mono c D I S J).trans t.exactCost.le)
    ((D.nonneg _ _).trans (h.lower _ _ t.sub t.basis))

theorem Exhausted.observe (x : Exhausted A (markedCost c Z) D B I)
    (h : Feasible A (markedCost c Z) D B I) (obs : Observe B Z Y) :
    Exhausted A (markedCost c Y) D B I :=
  fun _ _ t => x _ _ (obs.no_new_tie h t)

theorem mark_ceiling (c : Fin p → ℤ) (Z J : Selection p) :
    cost (markedCost c Z) J ≤ 4*cost c J := by
  rw [marked_formula]
  omega

end NR53
