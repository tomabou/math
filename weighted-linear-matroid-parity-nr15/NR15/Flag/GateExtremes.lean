import NR15.Flag.GateMod

/-! Two further rank-one consequences of FV1. Multiplying once on
the test side or the arm side and then taking constant coefficients
suffices to locate both extreme grades. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Pf.Tag.Setting
open NR53 NR53.Wedge NR53.Skew Module NR15.Tier.Tree Finset
open scoped Classical
variable {F N C H J : Type} [Field F] [DecidableEq N] [Fintype N] [Fintype C] [Fintype H]
  {o : C → H} {stem : H → N} {v : C → N → F}
  {start : Dual F (N → F)} {hub : N} {arm : J → N → F}
  {A : Wedge.Form F (N → F)} {U W : Submodule F (N → F)}
  {i j k : J} {x y z : N → F} {b : F} {p : H} {order : J → ℕ}

variable {B : Set J}
local notation "D" => direct o stem v start hub arm
variable (g : (direct o stem v start hub arm).NeutralFree A)
    (h : covers A start hub o stem v arm B U)

private theorem left {K E I : Type} [CommRing K] [IsDomain K]
    {c : Circuit K E I} {e f : E} {i : I}
    (a : c.result e i = 0) (b : c.result f i = 0) :
    c.value e i * (c.G f).coeff 0 = c.value f i * (c.G e).coeff 0 := by
  have z : c.Q e i * c.G f = c.Q f i * c.G e := by
    apply mul_left_cancel₀ c.nonzero
    rw [← mul_assoc,← mul_assoc,sub_eq_zero.mp a,sub_eq_zero.mp b]
    ring
  exact (Polynomial.constantCoeff.map_mul _ _).symm.trans
    ((congrArg Polynomial.constantCoeff z).trans (Polynomial.constantCoeff.map_mul _ _))

private theorem right {K E I : Type} [CommRing K] [IsDomain K]
    {c : Circuit K E I} {e : E} {i j : I}
    (a : c.result e i = 0) (b : c.result e j = 0) :
    c.value e i * (c.P j).coeff 0 = c.value e j * (c.P i).coeff 0 := by
  have z : c.Q e i * c.P j = c.Q e j * c.P i := by
    apply mul_left_cancel₀ c.nonzero
    rw [← mul_assoc,← mul_assoc,sub_eq_zero.mp a,sub_eq_zero.mp b]
    ring
  exact (Polynomial.constantCoeff.map_mul _ _).symm.trans
    ((congrArg Polynomial.constantCoeff z).trans (Polynomial.constantCoeff.map_mul _ _))

namespace NeutralFree
include g
theorem hub_value (e : Dual F (N → F)) :
    ((build g).circuit.G e).coeff 0 = MvPolynomial.C (e (axis F hub)) := by
  rw [Family.circuit,base]
  simp [build,table,matrixOf,augment,direct]

theorem start_value (i : J) :
    ((build g).circuit.P i).coeff 0 = MvPolynomial.C (start (arm i)) := by
  rw [Family.circuit,base]
  simp [build,table,matrixOf,augment,direct]

end NeutralFree

include g h

theorem cross_hub (a : i ∈ B) (e f : Dual F (N → F)) (m : e ∈ tests U) (n : f ∈ tests U) :
    e (arm i) * f (axis F hub) = f (arm i) * e (axis F hub) := by
  have t (w) (l : w ∈ tests U) : (build g).circuit.result w i = 0 :=
    g.vanish fun z => l _ (h i a z)
  have p := left (t e m) (t f n)
  rw [g.value,g.value,g.hub_value,g.hub_value,← map_mul,← map_mul] at p
  exact MvPolynomial.C_injective _ _ p

theorem cross_start (a : i ∈ B) (b : j ∈ B)
    (e : Dual F (N → F)) (m : e ∈ tests U) :
    e (arm i) * start (arm j) = e (arm j) * start (arm i) := by
  have t (k) (p : k ∈ B) : (build g).circuit.result e k = 0 :=
    g.vanish fun z => m _ (h k p z)
  have y := right (t i a) (t j b)
  rw [g.value,g.value,g.start_value,g.start_value,← map_mul,← map_mul] at y
  exact MvPolynomial.C_injective _ _ y

end NR15.Flag.Pf.Tag.Setting

