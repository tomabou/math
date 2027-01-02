import NR15.Tier.SlicePay
/-! A restricted cell and its full-size reference compute exactly
the same job data and every requested change-of-coordinate row. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal.Cell
open NR53 SignedTerminal NR15.Digit
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
variable (r : Passes F σ) (s : SignedTerminal.Solver r)

variable (d : Cell F)
open Wire.Reader (exposed)

theorem local_exposed (i k : ℕ) (t : i < 2*pairs d.x) (v : k < 2*pairs d.x) :
    exposed (map d.x) (Q d.reduced.x) (axisAt d.x i) (axisAt d.x k) =
      exposed (map d.x) (Q d.x) (axisAt d.x i) (axisAt d.x k) := by
  obtain ⟨i₀,y₀⟩ := (number d.x).surjective ⟨i,t⟩
  obtain ⟨k₀,z₀⟩ := (number d.x).surjective ⟨k,v⟩
  have e : (number d.x i₀).val = i := congrArg Fin.val y₀
  have f : (number d.x k₀).val = k := congrArg Fin.val z₀
  rw [← e,← f]
  exact (d.reduced.site.exposed_at d.values i₀ k₀).trans (d.site.exposed_at d.values i₀ k₀).symm

theorem local_grid : grid d.reduced.x = grid d.x := by
  change rectangle (rows d.x) (2*pairs d.x) (cell d.reduced.x) = _
  refine rectangle_congr fun i j t v => ?_
  change (if j < rows d.x then _ else K d.reduced.x (axisAt d.x i) (axisAt d.x j)) =
    (if j < rows d.x then _ else K d.x (axisAt d.x i) (axisAt d.x j))
  split
  · rfl
  let m := physicalAxis d.x d.f
  let a : Fin (2*pairs d.x) := ⟨i,t.trans_le (extent _)⟩
  let b : Fin (2*pairs d.x) := ⟨j,v⟩
  have w : (m a).val < NR53.Phys.Bands.Level.count d.X := (d.site.axis_row a).mp t
  have c : axisAt d.x i = (m a).val :=
    (tab_in _ _ a.isLt).symm.trans (d.site.axis_ids a)
  have u : axisAt d.x j = (m b).val :=
    (tab_in _ _ b.isLt).symm.trans (d.site.axis_ids b)
  rw [c,u]
  exact (d.reduced.site.view.kernel ((number d.x).symm a) ((number d.x).symm b) w).trans
    (d.site.view.kernel _ _ w).symm

theorem local_needle : needle d.reduced.x = needle d.x := by
  funext i
  by_cases t : i < 2*pairs d.x
  · unfold needle
    rw [tab_in _ _ (show i < 2*pairs d.reduced.x from t),tab_in _ _ t]
    obtain ⟨k,m⟩ := d.screen.centre
    have v : axisAt d.x (number d.x k).val = root d.x := by
      rw [d.site.address,m,d.site.root]
    have u := d.local_exposed i _ t (number d.x k).isLt
    rw [v] at u
    exact u
  exact (tab_out _ _ (le_of_not_gt t)).trans (tab_out _ _ (le_of_not_gt t)).symm

theorem local_map (p : 0 < rows d.x) : localMap d.reduced.x = localMap d.x := by
  change rectangle (changed d.x) (2*pairs d.x+1) (fun i k =>
    Q d.reduced.x (target d.x (atSlot d.x i)-1) (axisAt d.x (k-1))) = _
  refine rectangle_congr fun i j t v => ?_
  have e := (numbered_changes d.x).lower i t
  have h : target d.x (atSlot d.x i) ≠ 0 := of_decide_eq_true e.2.1
  have b := d.local_exposed (j-1) _ (by have := extent d.x;omega) e.1
  unfold target at h
  rw [Wire.Reader.exposed,Wire.Reader.exposed,ite_eq_right h,ite_eq_right h] at b
  exact b

end NR15.Tier.Deal.Cell

