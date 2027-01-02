import NR15.Chart.Mark
import NR53.DunlinBasisRow
import NR53.SpinLine
import NR53.ZeroSlack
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


def axes (a : Layout p S n) := Set.range a.leg ∪ Set.range a.unit

def input (u : Ext F (Fin n → F) →ₗ[F] F) (x : Ext F (Fin n → F)) :=
  fun i => u (cut (coord F i) x)

def output (u : Ext F (Fin n → F) →ₗ[F] F) (x : Ext F (Fin n → F)) :=
  fun i => u (basisElt F i * x)

def Curve (A : Mat F r p) (J : Selection p) (a : Layout p S n)
    (u : Ext F (Fin n → F) →ₗ[F] F) : Prop :=
  ∀ x, OnAxes (axes a) x →
    A *ᵥ Chart.coeff J (input u x ∘ a.leg) (output u x ∘ a.leg) + Chart.units a (output u x) = 0

def Saved (A : Mat F r p) (J : Selection p) (a : Layout p S n)
    (u : Ext F (Fin n → F) →ₗ[F] F) (D : Chart.Marks F) :=
  ∃ U : Chart.Change F p, Chart.Shows D U ∧ Curve (Chart.rewriteMat A U) J a u

theorem left_mem (a : Layout p S n) (i) : a.leg i ∈ axes a := .inl ⟨i,rfl⟩
theorem right_mem (a : Layout p S n) (i) : a.unit i ∈ axes a := .inr ⟨i,rfl⟩

theorem zero_input (u : Test) (g : OnAxes L x) (v : i ∉ L) : input u x i = 0 := by
  have h : cut (coord F i) x = cut (0 : Dual F (Fin n → F)) x := by
    apply g.cut_eq
    intro j p
    have e : i ≠ j := fun h => v (h.symm ▸ p)
    simp [axis,coord,e]
  simp [input,h]

theorem sum_vec (z : Vec) : (∑ i, z i • axis F i) = z := by
  funext i
  simp [Finset.sum_apply,axis,Pi.single_apply]

theorem sum_dual (f : Dual F (Fin n → F)) : (∑ i, f (axis F i) • coord F i) = f := by
  apply Spin.coordinates
  intro j
  simp [LinearMap.sum_apply,coord,axis,Pi.single_apply]


end NR15.Capture
