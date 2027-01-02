import NR15.Tier.UaCell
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


open Roll
variable {x x' : Roll.Layer F}

structure Aligned (x x' : Roll.Layer F) : Prop where
  data : x.1 = x'.1
  prices : x.2.1 = x'.2.1
  cells : ∀ i, SameScalars (x.2.2 i) (x'.2.2 i)

namespace Aligned
variable (w : Aligned x x')
include w

theorem depth : Roll.depth x = Roll.depth x' := by
  simp only [Roll.depth,w.data,fun i => (w.cells i).ht]

theorem active : Roll.active x = Roll.active x' := by
  funext i
  simp [Roll.active,(w.cells i).ht]

theorem pending : Roll.pending x = Roll.pending x' := by
  rw [Roll.pending,Roll.pending,Roll.pick,Roll.pick,w.active,w.data]

theorem pivot : Roll.pivot x = Roll.pivot x' := by
  rw [Roll.pivot,Roll.pivot,Roll.pick,Roll.pick,w.active,w.data]

theorem area (j : ℕ) : Collect.area x j = Collect.area x' j := by
  rw [Collect.area,Collect.area,w.data,w.active]

omit w in
theorem exposed {j i : ℕ} (h : Collect.area x j i = true) : 0 < (x.2.2 i).2.1 := by
  simp only [Collect.area,tab,Roll.active] at h
  split at h
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at h; exact h.1
  cases h

theorem line (j : ℕ) : Collect.line x j = Collect.line x' j := by
  have a : Collect.column x j (Collect.area x j) = Collect.column x' j (Collect.area x' j) := by
    funext i
    unfold Collect.column
    simp only [tab,← w.data,← w.area]
    split_ifs with h m
    · rw [(peek (w.cells i) (exposed m)).2.2]
    · rw [(peek (w.cells i) (exposed m)).2.2]
    all_goals rfl
  simp only [Collect.line,a]
  rw [w.area,w.prices,(w.cells j).len]

theorem tail : Aligned (Collect.tail x) (Collect.tail x') := by
  refine ⟨w.data,w.prices,fun i => ?_⟩
  simp only [Collect.tail,Collect.isolate,tab,Bool.false_eq_true,ite_false,w.pivot,w.data,w.area]
  split_ifs <;> first | exact SameScalars.refl _ | exact w.cells i

theorem kids : Aligned (Collect.kids x) (Collect.kids x') := by
  have l := (w.cells (Roll.pivot x)).len
  constructor
  · unfold Collect.kids
    simp only [← w.data,← w.pivot,← w.area]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext i
    simp only [tab]
    split_ifs with h m
    · rw [(peek (w.cells i) (exposed m)).2.1]
    all_goals rfl
  · simp only [Collect.kids,← w.pivot,← w.area,w.data,w.prices,l]
  intro i
  simp only [Collect.kids,tab,← w.pivot,← w.area,← w.data]
  split_ifs with h m
  · exact pop (w.cells i) (exposed m)
  all_goals exact SameScalars.refl _

end Aligned
end NR15.Small.Screen.Glaze
