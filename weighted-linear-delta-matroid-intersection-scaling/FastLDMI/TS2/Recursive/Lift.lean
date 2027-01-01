import FastLDMI.TS2.Recursive.Port

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Recursive

open Tier.Panel Numeric.Entry Numeric.Entry.Code
variable {i : ℕ} {K : Type} [Field K] {B G Q : PairTable i K}
    {A : ChartMat i K} {y : Face i K} {p q : Labels i}
    {T U : Type} [Fintype T] [Fintype U] [DecidableEq T] [DecidableEq U]

variable {P : Canopy T (Fin i) K} {D : Labels i → Cone.High T (Labels i) → K}

theorem coneMV (P : Canopy T (Fin i) K) (x : Axes (T ⊕ T) (Fin i) → K)
    (a : Cone.Slot T (Labels i)) :
    mv (Cone.matrix P.contact P.coeff) (x ∘ Canopy.unpack) a =
      mv P.expanded x (Canopy.unpack a) := by
  let e : Axes (T ⊕ T) (Fin i) ≃ Cone.Slot T (Labels i) :=
    ⟨Canopy.route,Canopy.unpack,Canopy.unpack_route,Canopy.route_unpack⟩
  unfold mv
  rw [←e.sum_comp]
  simp only [Function.comp_apply,Canopy.expanded,Canopy.route_unpack,e,
    Equiv.coe_fn_mk,Canopy.unpack_route]

theorem transfer (h : Cone.Lift P.coeff D) :
    Emits P.expanded (Matrix.of (Cone.pull P.contact D)) := by
  intro x r k
  have c : Cone.constrained P.contact P.coeff (x ∘ Canopy.unpack) := by
    intro a t
    rw [coneMV]
    rcases a with (i|i)|i
    · exact r _
    · exact (notMem_empty i ((Cone.leaf_mem _ _).mp t)).elim
    exact r _
  exact (coneMV P x (Cone.leaf k)).symm.trans (h.effective c k).symm

theorem advance {Z : Canopy (Fin (rows i)) (Fin i) K}
    (p : Emits Z.expanded B) {u : Fin i → Bool} (m : Scaling.support u = univ) (c : Fin i → ℤ) :
    Extracts (Carry.result (Z,u,c)).mat B := by
  unfold Carry.result Carry.support
  simp only [m]
  exact rename (connection p) (forCarry ..)

end Recursive

end
end FastLDMI.TS2
