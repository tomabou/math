import FastLDMI.Tier.Sectional.Probe
import FastLDMI.Tier.Sectional.Score
import FastLDMI.Tier.Sectional.Restrict

/-! # Restriction and union of nonsingular supports -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Sectional
open Polar Bundle Arbor
noncomputable section
variable {I J L K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq L] [Field K]
  {C P : I → Prop} {D : J → Prop} {E : L → Prop}
  {A : Matrix I J K} {B : Matrix J L K} {X Y : Matrix I I K}
  {i j : I}

variable [Fintype I] {F G : Polar.Change I K} {R : Rep I K}
  {U W : Finset I} {x : H I → K}

variable {q r : I → ℤ} {D E : Finset I} {l b : ℤ}

theorem bottom_mv (x : I → K) :
    graph ∅ (0:Matrix I I K) *ᵥ x = Sum.elim (0:I → K) x := by
  rw [graph_vec,zero_mulVec]
  ext i
  cases i <;> simp [put]

theorem stable_test :
    Stable F ↔ Shows (F * graph ∅ 0) ∅ := by
  rw [shows_iff]
  constructor
  · intro t x y
    rw [mom_eq,← mulVec_mulVec,bottom_mv] at y
    exact t x y
  intro t x y
  apply t
  rw [mom_eq,← mulVec_mulVec,bottom_mv]
  exact y

theorem trial_test :
    Stable (trial F U W) ↔ Shows (F * graph U 0) W := by
  have u := turn_coord K U ∅
  rw [show ∅ ∆ U = U by simp] at u
  have h := ((u.map F).map (turn K W)).test (∅:Finset I)
  rw [stable_test,trial,Matrix.mul_assoc,Matrix.mul_assoc,← h,turn_shows]
  rw [show ∅ ∆ W = W by simp]

theorem chart_partition (z : Split (lift C) (lift C) F) :
    Shows (F * graph U 0) W ↔
      Shows (part (lift C) F * graph (within C U) 0) (within C W) ∧
      Shows (part (lift (also C)) F * graph (within (also C) U) 0)
        (within (also C) W) := by
  have v : Split (lift (also C)) (lift (also C)) F := by
    rw [lift_other]
    exact z.other
  rw [← trial_test,stable_iff (trial_split z _ _),trial_part z,trial_part v,
    trial_test,trial_test]

theorem coord_empty (a : Shows ((1:Polar.Change I K) * graph ∅ 0) W) : W = ∅ := by
  rw [Matrix.one_mul] at a
  apply eq_empty_iff_forall_notMem.mpr
  intro i v
  have w : top W (graph ∅ (0 : Matrix I I K) *ᵥ (Pi.single i 1)) = 0 := by
    rw [bottom_mv]
    ext j
    by_cases u : j = i
    · subst j; simp [Polar.top,Polar.spot,v]
    by_cases j' : j ∈ W <;> simp [Polar.top,Polar.spot,u,j']
  have y := (shows_iff.mp a) _ w
  exact (one_ne_zero : (1:K) ≠ 0) (by simpa using congrFun y i)

theorem chart_inside (g : ∀ i ∈ U, C i)
    (a : Shows (part (lift C) F * graph U 0) W) : ∀ i ∈ W, C i := by
  have v : Split (lift (also C)) (lift (also C)) (part (lift C) F) := by
    rw [lift_other]
    exact (part_split ..).other
  have t := ((chart_partition v).mp a).1
  rw [lift_other,part_away,within_away (also C) U (fun i b h => h (g i b))] at t
  have h := coord_empty t
  intro i b
  by_contra n
  have y : i ∈ within (also C) W := (mem_within ..).mpr ⟨b,n⟩
  rw [h] at y
  contradiction

theorem chart_swap (z : Split (lift C) (lift C) F)
    (s : Shows (F * graph U 0) W)
    (a : Shows (part (lift C) F * graph (within C U) 0) D) :
    Shows (F * graph U 0) (D ∪ within (also C) W) := by
  have t := chart_inside (within_scope C U) a
  rw [chart_partition z,swapped_left t,swapped_right t]
  exact ⟨a,((chart_partition z).mp s).2⟩

theorem cut_peak (z : Split (lift C) (lift C) F) (s : Peak (F * graph U 0) q W) :
    Peak (part (lift C) F * graph (within C U) 0) q (within C W) := by
  refine ⟨((chart_partition z).mp s.showAt).1,fun D t => ?_⟩
  exact swap_le q (chart_inside (within_scope C U) t) (s.bound _ (chart_swap z s.showAt t))

theorem cut_high (z : Split (lift C) (lift C) F) (s : Peak (F * graph U 0) (extend C q r) W) :
    Peak (part (lift C) F * graph (within C U) 0) q (within C W) := by
  have t := cut_peak z s
  refine ⟨t.showAt,fun D a => ?_⟩
  exact extend_le q r (chart_inside (within_scope C U) a) (t.bound D a)

end
end FastLDMI.Tier.Sectional
