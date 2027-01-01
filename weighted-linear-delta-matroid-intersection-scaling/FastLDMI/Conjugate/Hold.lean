import FastLDMI.Conjugate.Pivot
import FastLDMI.Veil.Residual
import FastLDMI.Shear.Order

open Matrix Finset
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Conjugate
open Polar Arbor Unroll Replay
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D : Finset V} {A B L N G F O : Matrix V V K} {i j : V}
  {n k t : ℕ} {s E : Fin k → Event V K} {o : Event V K} {w : Path P D s}

structure Hold (D : Finset V) (G : Matrix V V K) : Prop where
  split : Split D G
  unit : IsUnit G.det
  fixed : ∀ i ∈ D, G i = (1 : Matrix V V K) i

namespace Hold
variable (z : Hold D G)
include z

theorem apply (p : i ∈ D) (L : Matrix V V K) : (G * L) i = L i := by
  simpa only [Matrix.one_mul] using Veil.same_mul (z.fixed i p) L

theorem inv : Hold D G⁻¹ := by
  refine ⟨z.split.inv,by rw [det_nonsing_inv,Ring.inverse_eq_inv]; exact z.unit.inv,fun i h => ?_⟩
  have x := z.apply h G⁻¹
  rw [mul_nonsing_inv _ z.unit] at x
  exact x.symm

theorem transpose : Hold D Gᵀ := by
  refine ⟨z.split.tr,by rw [det_transpose]; exact z.unit,fun i h => ?_⟩
  ext j
  rw [transpose_apply]
  by_cases p : j ∈ D
  · rw [z.fixed _ p,one_apply,one_apply];exact if_congr eq_comm rfl rfl
  have f : G j i = 0 := by by_contra n; exact p ((z.split n).mpr h)
  rw [f,one_apply,if_neg (show i ≠ j from fun c => p (c ▸ h))]

theorem mul (w : Hold D F) : Hold D (G*F) :=
  ⟨z.split.mul w.split,by rw [det_mul];exact z.unit.mul w.unit,
    fun i h => (z.apply h _).trans (w.fixed i h)⟩

theorem carry (L : Matrix V V K) :
    Ground.turn D (G * L) = G * Ground.turn D L := by
  ext i j
  by_cases b : i ∈ D
  · have r := congrFun (z.inv.transpose.apply b (L⁻¹)ᵀ) j
    rw [← transpose_mul,transpose_apply,transpose_apply] at r
    rw [z.apply b,Ground.turn,Ground.turn,of_apply,of_apply,if_pos b,if_pos b,
      Matrix.mul_inv_rev,r]
  rw [Ground.turn,of_apply,if_neg b,Matrix.mul_apply,Matrix.mul_apply]
  apply sum_congr rfl
  intro k _
  by_cases v : G i k = 0
  · rw [v,zero_mul,zero_mul]
  rw [Ground.turn,of_apply,if_neg (mt (z.split v).mpr b)]
end Hold

theorem one_hold (D : Finset V) : Hold D (1 : Matrix V V K) := by
  refine ⟨fun i j h => ?_,by simp,fun _ _ => rfl⟩
  by_cases p : i = j
  · rw [p]
  exact (h (by rw [one_apply,if_neg p])).elim

theorem fan_hold (a : Shear.Legal o.scope o) (h : ¬(D ∩ o.scope).Nonempty) :
    Hold D (Veil.act o) := by
  have e : o.hub ∉ D := fun x => h ⟨_,mem_inter.mpr ⟨x,a.hub⟩⟩
  refine ⟨?_,fan_unit a.on,fun i p =>
    Matrix.updateRow_ne (show i ≠ o.hub from fun y => e (y ▸ p))⟩
  intro i j r
  by_cases t : i = o.hub
  · subst i
    rw [Veil.act,fan,updateRow_self] at r
    exact iff_of_false e fun v => h ⟨_,mem_inter.mpr ⟨v,a.support _ r⟩⟩
  rw [Veil.act,fan,updateRow_ne t] at r
  exact (one_hold (K:=K) D).split r

end
end FastLDMI.Conjugate
