import NR53.Mirror

/-! Applying the same contraction to any union of whole parts. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I H G : Type} [Field F] [Fintype I] [DecidableEq I]
  {a : I → G} {A B C : Form F (I → F)} {P Q T : FamilyOut F I}
  {Z : Set I} {w : ℤ} {x : Ext F (I → F)}

omit [Fintype I] in
theorem SplitForm.by_groups [Finite G] (q : SplitForm a A B) (m : q.Silent Z)
    {P : H → FamilyOut F I} {Q : G → FamilyOut F I} {f : H → G}
    (r : ∀ k, Located (P k) {i | a i = f k}) (d : Central P)
    (h : ∀ k, Related (grouped P f k) (Q k) q.send) (S : Set G) :
    Mirror Z (Join P (f ⁻¹' S)) (Join Q S) A B := by
  have y : ∀ k, Located (grouped P f k) {i | a i = k} := by
    intro k w b x y u
    exact Join.place u (fun l j _ _ _ _ v => (r l v).more (fun _ t => Eq.trans t j))
  apply q.mirror m
  · rintro w x ⟨_,_,v⟩
    exact v.place (fun k _ _ _ _ _ u => (r k u).more (Set.subset_univ _))
  · intro w x
    rw [q.separates.joins y h S]
    have e (z) : Raw (Join (grouped P f) S) w z ↔ Raw (Join P (f ⁻¹' S)) w z := by
      constructor
      · rintro ⟨b,t,u⟩; exact ⟨_,_,u.from_groups⟩
      · rintro ⟨b,t,u⟩; exact Join.to_groups f u d S.toFinite
    simp_rw [e]

end NR53.Wedge

namespace NR53.Skew.Hubs.Guide
open Matrix Finset Wedge
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {B : Matrix I I F}
variable (g : Guide E)

def combined (h : Alt B) :
    SplitForm g.toHead (matrixForm h) (matrixForm (g.outside_alt h)) where
  localForm := matrixForm (g.internal_alt h)
  lift := g.forward
  separate i j a := by
    rw [matrix_at,internal,of_apply]
    exact ite_eq_right (fun b => a (Subtype.ext b))
  total i j := by
    change _ + ((matrixForm (g.outside_alt h)).pull g.forward).val _ _ = _
    rw [g.outer h,matrix_at,matrix_at,internal,of_apply]
    split <;> simp

end NR53.Skew.Hubs.Guide
