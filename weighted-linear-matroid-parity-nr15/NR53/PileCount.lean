import NR53.Pile

/-! The number of stored frames on this axis for which it was itself
the pivot. This counts each positive branch once rather than once per axis. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Pile
open Finset
variable {F : Type} [Field F] {h g : Pile F} {i j k q : ℕ}

def oldPins (h : Pile F) (i : ℕ) :=
  ∑ z ∈ range (h.2.1-1), if (h.2.2 (z+1)).2.1 = i then 1 else (0:ℕ)

def leads (h : Pile F) (i j : ℕ) :=
  oldPins h i + if 0 < h.2.1 ∧ j = i then 1 else 0

theorem no_lead (e : h.2.1 = 0) : leads h i j = 0 := by
  simp [leads,oldPins,e]

theorem leads_pop (e : 0 < h.2.1) (i j : ℕ) :
    leads h i j = leads (pop h) i (top h).2.1 + if j = i then 1 else 0 := by
  rcases h with ⟨a,_|(_|l),v⟩
  · exact (lt_irrefl _ e).elim
  · simp [leads,oldPins,pop,top,datum]
  · simp only [leads,oldPins,pop,top,datum,Nat.add_sub_cancel,Nat.succ_pos,true_and,sum_range_succ]

theorem Same.leads_eq (w : Same h g) (i j : ℕ) : leads h i j = leads g i j := by
  rw [leads,leads,oldPins,oldPins,← w.height]
  congr 1
  exact sum_congr rfl (fun z l => by rw [w.cells (z+1) (by have := mem_range.mp l; omega)])

theorem leads_add (a i j k : ℕ) (b : F) (z : Data F) (r : ℕ) :
    leads (add h a j b z r) i k = leads h i j + if k = i then 1 else 0 := by
  have l : Same (pop (add h a j b z r)) h := by
    constructor
    · simp [pop,add,top,datum]
    · simp [pop,add]
    · intro q u
      simp only [pop,add,Nat.add_sub_cancel] at u ⊢
      exact store_other _ _ u.ne
  rw [leads_pop (Nat.succ_pos h.2.1),l.leads_eq]
  simp [add,top,datum]

theorem leads_resize (a i j : ℕ) : leads (resize h a) i j = leads h i j := rfl

theorem leads_down (h : Pile F) (i j : ℕ) :
    leads (pop h) i (top h).2.1 ≤ leads h i j := by
  by_cases z : h.2.1 = 0
  · rw [no_lead (h:=pop h) (by simp [pop,z])]
    exact Nat.zero_le _
  rw [leads_pop (Nat.pos_of_ne_zero z)]
  exact Nat.le_add_right _ _

/-! Count successive runs at a given pivot. A switch or the bottom of the pile starts a new run. -/
def starts (h : Pile F) (i j : ℕ) :=
  if j = i ∧ (h.2.1 = 1 ∨ (top h).2.1 ≠ i) then 1 else 0

def streaks (h : Pile F) (i j : ℕ) : ℕ :=
  if _e : 0 < h.2.1 then streaks (pop h) i (top h).2.1 + starts h i j else 0
termination_by h.2.1
decreasing_by simp only [pop]; omega

theorem no_run (e : h.2.1 = 0) : streaks h i j = 0 := by
  rw [streaks,dite_eq_right (by omega)]

theorem runs_pop (e : 0 < h.2.1) (i j : ℕ) :
    streaks h i j = streaks (pop h) i (top h).2.1 + starts h i j := by
  rw [streaks,dite_eq_left e]

theorem Same.runs_eq {h g : Pile F} (w : Same h g) (i j : ℕ) : streaks h i j = streaks g i j := by
  by_cases e : 0 < h.2.1
  · rw [runs_pop e,runs_pop (h:=g) (by rw [← w.height];exact e),
      (w.prev e).runs_eq,starts,starts,w.height,w.last e]
  · rw [no_run (by omega : h.2.1 = 0),no_run (h:=g) (by rw [← w.height];omega)]
termination_by h.2.1
decreasing_by simp only [pop]; omega

theorem runs_add (a i j k : ℕ) (b : F) (z : Data F) (r : ℕ) :
    streaks (add h a j b z r) i k = streaks h i j +
      if k = i ∧ (h.2.1 = 0 ∨ j ≠ i) then 1 else 0 := by
  have l : Same (pop (add h a j b z r)) h := by
    constructor
    · simp [pop,add,top,datum]
    · simp [pop,add]
    · intro q u
      simp only [pop,add,Nat.add_sub_cancel] at u ⊢
      exact store_other _ _ u.ne
  rw [runs_pop (Nat.succ_pos h.2.1),l.runs_eq]
  simp [starts,add,top,datum]

theorem runs_resize (a i j : ℕ) : streaks (resize h a) i j = streaks h i j := by
  by_cases e : h.2.1 = 0
  · rw [no_run (h:=resize h a) e,no_run e]
  rw [runs_pop (h:=resize h a) (Nat.pos_of_ne_zero e),runs_pop (Nat.pos_of_ne_zero e)]
  rfl

theorem runs_down (h : Pile F) (i j : ℕ) :
    streaks (pop h) i (top h).2.1 ≤ streaks h i j := by
  by_cases z : h.2.1 = 0
  · rw [no_run (h:=pop h) (by simp [pop,z])]
    exact Nat.zero_le _
  rw [runs_pop (Nat.pos_of_ne_zero z)]
  exact Nat.le_add_right _ _

theorem runs_le (h : Pile F) (i j : ℕ) : streaks h i j ≤ leads h i j := by
  by_cases z : h.2.1 = 0
  · rw [no_run z];exact Nat.zero_le _
  rw [runs_pop (Nat.pos_of_ne_zero z),leads_pop (Nat.pos_of_ne_zero z)]
  exact Nat.add_le_add (runs_le (pop h) _ _) (by unfold starts;split_ifs <;> omega)
termination_by h.2.1
decreasing_by simp only [pop]; omega

/-! One extra token per nonempty pile whose pivot is elsewhere. Popping costs no token only if every child pivot survives. -/
def tokens (h : Pile F) (i j : ℕ) : ℕ :=
  streaks h i j + if 0 < h.2.1 ∧ j ≠ i then 1 else 0

theorem tokens_le (h : Pile F) (i j : ℕ) : tokens h i j ≤ streaks h i j + 1 := by
  unfold tokens
  split <;> omega

theorem tokens_zero (e : h.2.1 = 0) : tokens h i j = 0 := by
  simp [tokens,no_run e,e]

theorem tokens_pop (e : 0 < h.2.1) (i j : ℕ) :
    tokens (pop h) i (top h).2.1 ≤ tokens h i j ∧
    (tokens (pop h) i (top h).2.1 = tokens h i j →
      0 < (pop h).2.1 ∧ ((top h).2.1 = i → j = i)) := by
  rw [tokens,tokens,runs_pop e,starts]
  have b : (pop h).2.1 = h.2.1-1 := rfl
  split_ifs <;> omega

end NR53.Front.Pile
