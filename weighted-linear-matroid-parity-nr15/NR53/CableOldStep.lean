import NR53.CableIndex
import NR53.StreakApply

/-! The column saved by an old replacement is the image of its own unit vector just after that replacement. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin
open Matrix Finset Module Skew Replace Replace.Adaptive Replace.Streak
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
variable {σ : Session F I} {o b k r : ℕ} {i j a : I} {z : Mem F}
variable {κ μ : Archive F I}

namespace Archive
variable (κ : Archive F I)

def deltaAt (o : ℕ) := (oldRule κ.packet.2.1 o (Replace.rows κ.packet o)).2

theorem delta_in (h : (κ.flags o).1 = (κ.axes j).val) (i : I) :
    κ.deltaAt o (κ.axes i).val = offset j (κ.col o) i := by
  change (oldRule (κ.width,κ.flags) _ _).2 _ = _
  simp only [oldRule,h,tab_in _ _ (κ.axes i).isLt,unit_at,offset]
  rfl

theorem delta_out (h : κ.width ≤ k) : κ.deltaAt o k = 0 :=
  by simp [deltaAt,oldRule,tab,Nat.not_lt.mpr (show κ.packet.2.1.1 ≤ k from h)]

theorem product_step (z : Mem F) (o : ℕ) :
    κ.product (o+1) z = κ.product o (chip ((κ.flags o).1,κ.deltaAt o) z) := by
  unfold product
  rw [Replace.seq]
  rfl

theorem found (m : o < κ.count) (h : (κ.flags o).1 = (κ.axes j).val) :
    κ.answer.2.2 o = κ.product (o+1) (unit F (κ.axes j).val) := by
  have r : κ.answer.2.2 o = κ.product o (Replace.rows κ.packet o) :=
    ((Replace.output_ok true κ.packet) _ m).2
  rw [r,κ.product_step,h]
  apply congrArg
  funext k
  simp only [chip_at]
  by_cases d : k < κ.width
  · obtain ⟨i,y⟩ := κ.axes.surjective ⟨k,d⟩
    have e : (κ.axes i).val = k := congrArg Fin.val y
    rw [← e,κ.delta_in h,unit_at,unit_at,offset]
    change κ.col o i = _
    simp [axis]
  have e : k ≠ (κ.axes j).val := fun e => d (e.symm ▸ (κ.axes j).isLt)
  rw [κ.delta_out (le_of_not_gt d)]
  simp [unit,e,Replace.rows,rectangle,tab,show o < κ.packet.1 from m,
    show ¬ k < κ.packet.2.1.1 from d]

end Archive

/-! Aggregation of the old displacements commutes with every prefix of the replacement execution. -/
section

def Archive.total (κ : Archive F I) (o k : ℕ) (i : ℕ) :=
  ∑ r ∈ range k, κ.deltaAt (o+r) i

structure SameKey (κ : Archive F I) (o b : ℕ) (j : I) : Prop where
  old : ∀ r ≤ b, o+r < κ.count
  pin : ∀ r ≤ b, (κ.flags (o+r)).1 = (κ.axes j).val
  unit : ∀ r ≤ b, κ.col (o+r) j = 1

namespace SameKey
variable (u : SameKey κ o b j)
include u

theorem unused (w : k ≤ b) : κ.deltaAt (o+k) (κ.axes j).val = 0 := by
  rw [κ.delta_in (u.pin k w),offset,u.unit k w]
  simp [axis]

theorem atStep (w : k ≤ b+1) (z : Mem F) :
    κ.product (o+k) z =
    κ.product o (chip ((κ.axes j).val,κ.total o k) z) := by
  induction k generalizing z with
  | zero =>
    apply congrArg (κ.product o)
    funext i
    simp [chip_at,Archive.total]
  | succ k ih =>
    rw [← Nat.add_assoc,κ.product_step,ih (by omega),u.pin k (by omega)]
    apply congrArg
    funext i
    simp only [chip_at,u.unused (by omega : k ≤ b),Archive.total,sum_range_succ]
    ring

theorem entry (w : k ≤ b+1) (i : I) :
    κ.total o k (κ.axes i).val =
    offset j (Streak.merge j (fun r => κ.col (o+r)) k) i := by
  rw [displacement]
  exact sum_congr rfl (fun r h => κ.delta_in (u.pin _ (by have := mem_range.mp h;omega)) i)

end SameKey

end

/-! An old step built from the total column returns precisely the last physical column, before solving any kernel problem. -/
section

structure PackedOld (κ : Archive F I) (o b : ℕ) (j : I) (μ : Archive F I) (k : ℕ) :
    Prop extends SameKey κ o b j where
  new : k < μ.count
  axes : ∀ i, (μ.axes i).val = (κ.axes i).val
  pinKey : (μ.flags k).1 = (μ.axes j).val
  values : ∀ i, μ.col k i = Streak.merge j (fun r => κ.col (o+r)) (b+1) i

namespace PackedOld
variable (p : PackedOld κ o b j μ k)
include p

theorem total : μ.deltaAt k = κ.total o (b+1) := by
  funext s
  by_cases h : s < μ.width
  · obtain ⟨i,e⟩ := μ.axes.surjective ⟨s,h⟩
    have y : (μ.axes i).val = s := congrArg Fin.val e
    rw [← y,μ.delta_in p.pinKey,p.axes,p.entry le_rfl,offset,offset,p.values]
  have d : κ.width = μ.width := by
    simpa using Fintype.card_congr (κ.axes.symm.trans μ.axes)
  rw [μ.delta_out (le_of_not_gt h)]
  symm
  apply sum_eq_zero
  intro s _
  exact κ.delta_out (by omega)

theorem advance (h : μ.product k = κ.product o) :
    μ.product (k+1) = κ.product (o+(b+1)) := by
  apply LinearMap.ext
  intro z
  rw [μ.product_step,h,p.pinKey,p.axes,p.total,p.atStep le_rfl]

theorem answer (h : μ.product k = κ.product o) :
    μ.answer.2.2 k = κ.answer.2.2 (o+b) := by
  rw [μ.found p.new p.pinKey,κ.found (p.old b le_rfl) (p.pin b le_rfl),
    p.advance h,p.axes,← Nat.add_assoc]

end PackedOld

end

end NR53.Wedge.Spin
