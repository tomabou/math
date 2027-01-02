import NR15.Capture.Inputs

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


namespace Planes
variable (c : Planes a X q)
include c
theorem outputs (x : W) (g : ∀ z, u (push (applyRows X) z) = v z) :
    output v x ∘ a.leg =
      Chart.leftMix a.peer q (output u (push (applyRows X) x)) ∘ a.leg := by
  funext i
  unfold output Chart.leftMix
  simp only [Function.comp_apply,←g,map_mul,basisElt,push_gen,rows_at,c.legs,
    map_add,map_smul,add_mul,smul_mul_assoc,smul_eq_mul]

theorem rows (x : W) (g : ∀ z, u (push (applyRows X) z) = v z) :
    Chart.units a (output v x) = Chart.units a (output u (push (applyRows X) x)) := by
  funext i
  unfold Chart.units
  split
  · simp only [output,←g,basisElt,map_mul,push_gen,rows_at,c.units]
  · rfl
end Planes

open NR15.Chart

theorem Curve.mix {U : Chart.Change F p} (c : Planes a X q) (ok : IsUnit X)
    (h : Curve (rewriteMat A U) J a u) (g : ∀ z, u (push (applyRows X) z) = v z) :
    let t₀ := correction_valid J («W»:=coordinates a q) (c.nonzero ok)
    Curve (rewriteMat A (U.thenUse (Chart.axes t₀))) J a v := by
  intro t₀ x l
  have k := h _ (c.stays l)
  rw [rewrite_mul,c.inputs l g,right_coord] at k
  rw [rewrite_mul,c.outputs x g,left_coord,c.rows x g]
  let y := output u (push (applyRows X) x)
  let z := coeff J (plane (Chart.transpose ∘ coordinates a q) (input v x ∘ a.leg)) (y ∘ a.leg)
  have b₀ : coeff J (input v x ∘ a.leg) (plane (coordinates a q) (y ∘ a.leg)) =
      (Chart.axes t₀).vec z :=
    (plane_coeff («W»:=coordinates a q) (c.nonzero ok) _ _ _).symm
  rw [b₀]
  change A *ᵥ U.vec.symm ((Chart.axes t₀).vec.symm ((Chart.axes t₀).vec z)) + _ = _
  rw [LinearEquiv.symm_apply_apply];exact k

theorem Saved.mix [DecidableEq F] (h : Saved A J a u D) (ok : IsUnit X)
    (c : Planes a X (fun i => (w₀ i.val).2)) (g : ∀ z, u (push (applyRows X) z) = v z)
    (r : Branched.Names a v₀) (m₀ : Masks l₀ J S) :
    Saved A J a v (adjusted p v₀ l₀.1 w₀ D) := by
  obtain ⟨U,k,b⟩ := h
  let M := coordinates a (fun i => (w₀ i.val).2)
  have z := correction_valid J («W»:=M) (c.nonzero ok)
  refine ⟨U.thenUse (Chart.axes z),k.thenUse z ?_,b.mix c ok g⟩
  intro i
  have o := r.other i
  rw [r.tip] at o
  simp only [adjusted,tab_in _ _ i.isLt,adjustCell,o,r.tip,M,Chart.coordinates,correction,m₀.pair]


end NR15.Capture
