import NR15.Tier.UaPaint
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen.Glaze
open NR15.Chamber
open NR53 Front Phys Wedge Wedge.Spin Matrix Finset Classical
open NR53.Phys.Reader NR53.Phys.Reader.Collect
open NR53.Repair NR53.Repair.Actual
variable {F : Type} [Field F] {n a : ℕ} [DecidableEq F]
  {i j : Fin n} {k q : ℕ} {u v : Pile F} {z y : Cabinet F}
  {h : Fin n → Pile F} {p π s : Fin n → ℤ} {P : FamilyOut F (Fin n)}
  {d : Plate F n} {L : Set (Fin n)}
set_option maxHeartbeats 850000


theorem peek (e : SameScalars u v) (m : 0 < u.2.1) :
    u.top.1 = v.top.1 ∧ u.top.2.1 = v.top.2.1 ∧ u.top.2.2.1 = v.top.2.2.1 := by
  have a := e.val _ (Nat.sub_lt m Nat.one_pos)
  rw [Pile.top,Pile.top,← e.ht]
  exact ⟨congrArg (fun c : Cell F => c.1) a,
    congrArg (fun c : Cell F => c.2.1) a,congrArg (fun c : Cell F => c.2.2.1) a⟩

theorem pop (e : SameScalars u v) (m : 0 < u.2.1) : SameScalars u.pop v.pop :=
  ⟨(peek e m).1,congrArg (·-1) e.ht,fun i h => e.val i (lt_of_lt_of_le h (Nat.sub_le _ _))⟩

open Pile
theorem factor (e : SameScalars u v) : Pile.factor u = Pile.factor v :=
  congrArg (fun t : ℕ × ℕ × F => t.2.2) e.head

theorem suffix (e : SameScalars u v) (q : ℕ) :
    Pile.factor (sliceAt u q) = Pile.factor (sliceAt v q) := by
  cases q with
  | zero => exact factor e
  | succ q =>
    change (Pile.prefixAt u (u.2.1-(q+1))).2.2 = (Pile.prefixAt v (v.2.1-(q+1))).2.2
    rw [← e.ht,e.same (Nat.sub_le _ _)]

theorem probe (e : SameScalars u v) : Balance.probe u = Balance.probe v := by
  have w (j : ℕ) (t : j ≤ u.2.1) :
      Pile.total (sliceAt u j) = Pile.total (sliceAt v j) := by
    cases j with
    | zero =>
      rw [slice_zero,slice_zero,Pile.total,Pile.total,← e.ht,e.len,e.same le_rfl]
    | succ j =>
      have a : u.2.1-(j+1) < u.2.1 := by omega
      have m := congrArg (fun c : Cell F => c.1) (e.val _ a)
      change (u.2.2 (u.2.1-(j+1))).1 + (Pile.prefixAt u (u.2.1-(j+1))).1 =
        (v.2.2 (v.2.1-(j+1))).1 + (Pile.prefixAt v (v.2.1-(j+1))).1
      rw [← e.ht,e.same a.le]
      exact congrArg (fun i : ℕ => i + (Pile.prefixAt v (u.2.1-(j+1))).1) m
  have g : Pile.total u = Pile.total v := by simpa [slice_zero] using w 0 (Nat.zero_le _)
  funext s
  have t : Balance.mark u s = Balance.mark v s := by
    funext j
    simp only [Balance.mark,← e.ht,decide_eq_true_eq]
    by_cases a : j < u.2.1
    · rw [if_pos a,if_pos a,Balance.age,Balance.age,w _ a.le,g]
    rw [if_neg a,if_neg a]
  rw [Balance.probe,Balance.probe,factor e,suffix e,Balance.index,Balance.index,e.ht,t]

end NR15.Small.Screen.Glaze
