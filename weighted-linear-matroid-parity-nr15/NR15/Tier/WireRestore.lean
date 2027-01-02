import NR15.Tier.WireTrace

/-! Single-branch release with the actual coordinate map. -/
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

include z

theorem map_prior (q : View A root h a B u) (l : Alt B)
    (g : ∀ i k, a i = a k → B i k = 0) :
    ∃ v, View A root (previous a j d h) (pin a j d) (prior a j d B) v ∧
      ∀ i, u i = offsetMap (fun _ => j) (PlateUse.scalar a j d) (v i) := by
  let f := offsetMap (fun _ => j) (PlateUse.scalar a j d)
  refine q.withMap (M := f) (z.fixed_down q.fixed) (fun i => z.parent i q.fixed) ?_ ?_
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

end Branch

open PlateUse
theorem Settlement.map_prior (q : Settlement A root s p h a B u) (z : Branch s p h a j d P t) :
    ∃ v, Settlement A root s (earlier a j d p) (previous a j d h) (pin a j d)
        (PlateUse.prior a j d B) v ∧ ∀ i, u i = NR15.Tier.Wire.act j (PlateUse.scalar a j d) (v i) := by
  obtain ⟨v,y,e⟩ := z.map_prior q.view q.alt q.clean
  exact ⟨v,⟨y,q.sign,z.shelf_down q.view.fixed q.shelf,z.valid_down q.valid,
    z.charged.alt.add (Board.single_alt q.alt _ _),z.prior_clean q.view q.clean⟩,
    fun i => (e i).trans (NR15.Tier.Wire.offset_eq _ _ _)⟩

end NR53.Phys
