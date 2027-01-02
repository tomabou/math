import NR15.Capture.Bridge

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Capture


open NR53 Matrix Finset Module Skew NR53.Branched
open NR53.Wedge NR53.Wedge.Spin
open scoped Classical symmDiff
variable {F : Type} [Field F] {r p n m : ℕ}
  {A : Mat F r p} {J V K : Selection p} {S T : Selection r}
  {a : Layout p S n} {b : Layout p T m}
  {D : Chart.Marks F}
  {u v : Ext F (Fin n → F) →ₗ[F] F}
  {x y : Ext F (Fin n → F)} {B : Wedge.Form F (Fin n → F)}
  {z w : Fin n → F} {i j : Fin n} {L : Set (Fin n)}
local notation "Vec" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F

variable {X : Matrix (Fin n) (Fin n) F} {G : Wedge.Form F (Fin n → F)}
  {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : (Fin n → F) →ₗ[F] (Fin n → F)} {q : Fin n → F × F}
  {v₀ : Branched.Addr} {l₀ : Ordinary.Answer} {w₀ : Chart.MixTable F}


structure Planes (a : Layout p S n) (X : Matrix (Fin n) (Fin n) F)
    (q : Fin n → F × F) : Prop where
  legs : ∀ i : Chart.Axis p, X (a.leg i) =
    (q (a.leg i)).1 • axis F (a.leg i) + (q (a.leg i)).2 • axis F (a.peer (a.leg i))
  units : ∀ i : ↥S, X (a.unit i) = axis F (a.unit i)

theorem invertible {a b c d e f g h : F} (x : a*e+b*g = 1) (y : a*f+b*h = 0)
    (z : c*e+d*g = 0) (w : c*f+d*h = 1) : a*d-b*c ≠ 0 := by
  have v : (a*d-b*c)*(e*h-f*g) = 1 := by
    calc
      _ = (a*e+b*g)*(c*f+d*h) - (a*f+b*h)*(c*e+d*g) := by ring
      _ = _ := by rw [x,y,z,w];ring
  intro t;rw [t,zero_mul] at v;exact zero_ne_one v

namespace Planes
variable (c : Planes a X q)
include c

theorem dot (Y : Matrix (Fin n) (Fin n) F) (i : Chart.Axis p) (j : Fin n) :
    (X * Y) (a.leg i) j = (q (a.leg i)).1 * Y (a.leg i) j +
      (q (a.leg i)).2 * Y (a.peer (a.leg i)) j := by
  change X (a.leg i) ⬝ᵥ (fun k => Y k j) = _
  rw [c.legs,add_dotProduct,smul_dotProduct,smul_dotProduct,axis_dot,axis_dot]
  rfl

theorem nonzero (p₀ : IsUnit X) (i : Fin p) : Chart.det2 (Chart.coordinates a q i) ≠ 0 := by
  obtain ⟨U,rfl⟩ := p₀
  let Y := (↑U⁻¹ : Matrix (Fin n) (Fin n) F)
  have h (b d : Bool) := c.dot Y (i,b) (a.leg (i,d))
  have g : (↑U:Matrix (Fin n) (Fin n) F) * Y = 1 := U.val_inv
  have k : a.leg (i,false) ≠ a.leg (i,true) := fun h => by simpa using a.pair h
  have x := h false false
  have y := h false true
  have z := h true false
  have w := h true true
  simp only [g,Matrix.one_apply,Layout.peer_leg,Bool.not_true,Bool.not_false,
    k,k.symm,ite_true,ite_false] at x y z w
  rw [add_comm] at z w
  exact invertible x.symm y.symm z.symm w.symm

end Planes

end NR15.Capture
