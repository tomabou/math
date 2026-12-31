import NR53.Settlement
import NR53.PlateParts

/-! Scalar and matrix conditions for putting back a single
branch as a physical wire. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {d : Plate F n} {P : FamilyOut F (Fin n)}
  {K : Matrix (Fin n) (Fin n) F}
variable {t : ℕ}
namespace Branch
open PlateUse
variable (z : Branch s p h a j d P t)

section

include z

theorem charged : Board.Legal s (earlier a j d p) (PlateUse.block a j d) := by
  refine ⟨?_,?_⟩
  · apply Wedge.alt_of_entries
    · intro i; simp [PlateUse.block,d.alt.diagonal]
    intro i k
    by_cases m : a i = j ∧ a k = j
    · rw [PlateUse.block,Matrix.of_apply,Matrix.of_apply,ite_eq_left m,ite_eq_left m.symm,d.alt.entry]
    simp [PlateUse.block,m,show ¬(a k = j ∧ a i = j) by tauto]
  intro i k b
  rw [PlateUse.block,Matrix.of_apply] at b
  split at b
  next v =>
    simp only [earlier,replacePart,ite_eq_left v.1,ite_eq_left v.2]
    exact z.info.legal _ v.1 _ v.2 b
  exact (b rfl).elim

omit z in
theorem inside (i k) (b : PlateUse.block a j d i k ≠ 0) : a i = a k := by
  rw [PlateUse.block,Matrix.of_apply] at b
  split at b
  next v => exact v.1.trans v.2.symm
  exact (b rfl).elim

theorem shears (y : s j = 1 ∨ s j = -1) : Board.Shears s (earlier a j d p) a j (PlateUse.scalar a j d) := by
  refine ⟨y,fun i w => ?_⟩
  simp only [PlateUse.scalar,replacePart,Pi.zero_apply] at w
  split at w
  next v =>
    have u := z.info.price i v w
    simpa only [earlier,replacePart,z.fixed,v,↓reduceIte,true_and] using And.intro u.2.symm u.1
  exact (w rfl).elim

theorem recover : Board.spread (earlier a j d p) a j t = p := by
  funext i
  rw [Board.spread,z.fixed]
  by_cases v : a i = j
  · simp only [earlier,replacePart,ite_eq_left v,z.price i v,stretch]
    split_ifs <;> first | rfl | (subst i;omega)
  simp [earlier,replacePart,v]

theorem split_value (q : ∀ i k, a i = a k → B i k = 0)
    (i k) (v : a i = j) (r : a k = j) : prior a j d B i k = d.K i k := by
  have l := z.fixed
  simp [prior,singleShear,PlateUse.block,v,r,q i k (v.trans r.symm),q j k (l.trans r.symm),
    q i j (v.trans l.symm)]

end

/-! Opening one positive branch preserves the original
bilinear data at all pairs of axes. -/
section

include z

theorem prior_view (q : View A root h a B u) (l : Alt B)
    (g : ∀ i k, a i = a k → B i k = 0) :
    ∃ v, View A root (previous a j d h) (pin a j d) (prior a j d B) v := by
  let f := offsetMap (fun _ => j) (PlateUse.scalar a j d)
  refine q.descend (M := f) (z.fixed_down q.fixed) (fun i => z.parent i q.fixed) ?_ ?_
  · intro k x
    by_cases w : k = j
    · subst k
      refine (q.trees _ z.fixed).lower z.points z.info (fun _ y => down y)
        (z.cell q.fixed) ?_ ?_ (fun i y k u => z.split_value g i k y u)
      · intro i y; rw [prev i y]; exact Pile.Same.refl _
      · intro i y; change a i = j at y
        unfold f
        rw [offset_axis,Plate.axis_at]
        simp [PlateUse.scalar,replacePart,y]
    refine ⟨u,q.same_lower x (z.other q.fixed k x w) ?_ ?_⟩
    · intro i y
      simp [f,offset_axis,PlateUse.scalar,replacePart,y,w]
    · intro i y
      simp only [previous,replacePart,y,ite_eq_right w]
      exact Pile.Same.refl _
  · intro i k m
    have v : ¬(a i = j ∧ a k = j) := fun y => m (y.1.trans y.2.symm)
    rw [prior,Matrix.add_apply,PlateUse.block,Matrix.of_apply,ite_eq_right v,zero_add]
    exact offset_single l _ _ _ _

theorem prior_clean (q : View A root h a B u) (g : ∀ i k, a i = a k → B i k = 0)
    (i k) (m : pin a j d i = pin a j d k) : prior a j d B i k = 0 := by
  have r := (z.parent i q.fixed).symm.trans ((congrArg a m).trans (z.parent k q.fixed))
  by_cases y : a k = j
  · rw [z.split_value g _ _ (r.trans y) y]
    exact z.info.distinct _ (r.trans y) _ y (by rwa [← down (r.trans y),← down y])
  simp [prior,PlateUse.block,singleShear,PlateUse.scalar,replacePart,r,y,g i k r]

end

end Branch

end NR53.Phys
