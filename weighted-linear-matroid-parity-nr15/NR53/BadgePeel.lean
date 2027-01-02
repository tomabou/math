import NR53.BadgeUnseal
import NR53.BadgeUse

/-! Assemble all local preimage rules on a layer of recorded plates. Replacing internal owner names with actual heads preserves the emitted IDs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys
open Finset Matrix Module Skew Skew.Hubs Front Wedge Wedge.Recover Reprice Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {i j : Fin n}
  {root : Fin n → Fin n} {A B : Matrix (Fin n) (Fin n) F}
  {u : Fin n → Fin n → F}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {o : H → Prop}
  {K L : Type} [DecidableEq L] {τ : Task K n} {f : L → K}
  {T : Set H} {Z : Finset (Fin n)} {J : Finset L} {w : ℤ}
variable {pay : L → ℤ} {Q : H → Tagged F (Fin n) L}
variable {α : Fin n → L → Prop} {X : Set (Fin n)} {q : Tagged F (Fin n) L}
variable {k : H} {G : Fin n → Tagged F (Fin n) L}
  {N : H → Fin n → Tagged F (Fin n) L}
namespace Badged
variable (z : Peel R s p h P o)

def children (N : H → Fin n → Tagged F (Fin n) L) (a : z.Tops) :=
  N (z.boss a) a.val

theorem downstairs {v : Inventory F L n}
    (u : Contents α v s (R.hub k) {i | R.ofAxis i = k} (Q k) (z.d k) (N k))
    {J : Finset L} {w b : ℤ} {x y : Ext F (Fin n → F)} (d : Q k J w b x y) :
    ∃ a, Wedge.Raw (Wedge.Recover.parts (children z N) z.boss k J) w a ∧ z.split.send a = x := by
  obtain ⟨a,⟨b,c,l⟩,rfl⟩ := u.back d
  refine ⟨a,⟨b,c,l.shift_owner (g:=Subtype.val) ?_⟩,?_⟩
  · intro i t
    have m : R.ofAxis i = k := t.1
    have r : z.pin i = i := by rw [Peel.pin,m];exact t.2
    refine ⟨⟨i,r⟩,m,rfl,?_⟩
    change N k i = N (R.ofAxis i) i
    rw [m]
  · have v : OnAxes {i | R.ofAxis i = k} a := by
      exact l.join.place (fun i t _ _ _ _ e =>
        ((u.lower i t).shelf.place e).more ((z.valid k).inside.subset i t))
    symm
    change Wedge.push _ ((matrixForm (z.d k).alt).C a) =
      Wedge.push z.L ((matrixForm z.K_alt).C a)
    have g : (matrixForm (z.d k).alt).C a = (matrixForm z.K_alt).C a := by
      apply v.form_eq
      intro i e j m
      rw [matrix_at,matrix_at,Peel.K,of_apply,show R.ofAxis i = k from e,
        show R.ofAxis j = k from m,ite_eq_left rfl]
    rw [g]
    apply (v.contract _).image_eq
    intro i e
    rw [Plate.axis_at,z.shear.entry,Peel.coeff,Wedge.home,show R.ofAxis i = k from e]

end Badged

end NR53.Phys
