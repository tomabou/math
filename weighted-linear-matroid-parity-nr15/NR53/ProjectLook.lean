import NR53.ProjectMinus
import NR53.StackPop

/-! P.21.1 on the actual numerical stack, with the old and new equality matrices and the single source. A minus column is only two scalar axes even through simultaneous openings. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}
namespace Look
variable (w : Look R x P)
include w
variable {i : Fin n} {y z : Fin n → F}

def previous := w.guide.outside (trimmed D x.1.1.1.2).B
def current := (trimmed w.peel.family (hopBack x).1.1.1.2).B
def project := w.guide.projected (w.peel.tight w.mid)
def minus := backward (evalAt n (climb x).1.1.1.2) (Wedge.home w.parts) w.peel.coeff

theorem minus_eq (i : Fin n) :
    w.minus (Skew.axis F i) = Skew.axis F i -
      (if w.price (w.guide.stage.pin i) = w.price i then w.peel.coeff i else 0) •
        Skew.axis F (w.guide.stage.pin i) := by
  rw [← w.priced,minus,backward,offset_axis,Pi.neg_apply,neg_smul,← sub_eq_add_neg]
  rfl

theorem restored (y : Fin n → F) : (w.peel.tight w.mid).lift (w.minus y) = y :=
  (pull_iso w.peel.shear).1 y

theorem project_minus (y : Fin n → F) :
    w.project (w.minus y) = restrictAxes w.guide.active y := by
  rw [project,Guide.projected,LinearMap.comp_apply,w.restored]

theorem separate_minus (l : Apart w.parts.ofAxis z y) :
    Apart w.parts.ofAxis z (w.minus y) := l.back _ _

theorem cross (l : Apart w.parts.ofAxis z y) (e : w.guide.Passive y) :
    z ⬝ᵥ w.current *ᵥ w.minus y = w.project z ⬝ᵥ w.previous *ᵥ y := by
  have t := w.endTime.projected_pair (q:=w.peel.tight w.mid)
    (x:=z) (y:=w.minus y) (w.separate_minus l) (by rw [w.restored];exact e)
  rw [w.restored] at t
  exact t

theorem cross_base (e : w.guide.Passive y) :
    eqRow w.peel.family (hopBack x).1.1 ⬝ᵥ w.minus y =
      w.guide.pullRow (eqRow D x.1.1) ⬝ᵥ y := by
  have t := w.endTime.projected_source (q:=w.peel.tight w.mid) (y:=w.minus y)
    (w.peel.input w.mid) (by rw [w.restored];exact e)
  rw [w.restored] at t
  exact t

theorem inherit_rank (l : Apart w.parts.ofAxis z (Skew.axis F j))
    (d : w.project z = Skew.axis F i) (e : w.guide.velocity j = 1) :
    z ⬝ᵥ w.current *ᵥ w.minus (Skew.axis F j) = w.previous i j := by
  rw [w.cross l (Guide.passive_ax e),d,axis_dot]
  exact dot_axis _ _

end Look
end NR53.Front
