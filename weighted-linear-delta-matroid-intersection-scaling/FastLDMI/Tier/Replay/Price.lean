import FastLDMI.Tier.Replay.Geometry

/-! # A change of adaptive hub does not change the total budget -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Replay
open Polar Arbor Traverse Stream MM MM.Schur Polar.Frontier
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k j t u : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {F : Jobs V K k} {r : Axis V} {D : Finset (Fin m)}
  {X : Square K m k} {R : Rect K k m} {Y : Sq K m} {q : V → ℤ}
  {A : Polar.Change (Fin m) K} {v : Reform.Archive K k m}
  {policy : Policy} {x y : Traverse.State V K} {i l : V}
  {w : Traverse.View V K} {d : ℤ} {a b c p : ℕ} {es : List (Traverse.Entry V K)}
  {α β : Fin k} {f g : Fin m}



open Sectional Route
variable {C : Fin m → Prop} {J : Finset V} {A₁ A₂ : Polar.Change (Fin m) K}

open Material
variable {G : Sq K (m+n)} {Z : Grid (Fin m) (Fin n) K} {w₀ u₀ : Fin n}
  {Z₀ : Square K m k} {B : Matrix V V K}

variable {z : Locus policy F}

namespace Run
variable (h : Run z r e B X D v R)
include h


theorem price_step (α : Fin k) :
    plan z e D v (α.val+1) = raised (Trial.region e (F α)) (v.plan.step α).hub
      (F α).item.len (plan z e D v α) := by
  ext j
  rw [plan,h.correct.price,raised]
  by_cases u : Trial.region e (F α) j
  · rw [extend_eq u,if_pos (show e.symm j ∈ (F α).item.scope from u)]
  rw [extend_ne u,if_neg (show e.symm j ∉ (F α).item.scope from u)]

theorem sum_price (d : t ≤ k) : (∑ j, plan z e D v t j) = -z.budget e D t := by
  induction t with
  | zero =>
    rw [Locus.budget,start_level,neg_neg]
    rfl
  | succ t ih =>
    let α : Fin k := ⟨t,d⟩
    have y := h.correct.center z.ordered h.answers α
    have u := tax_eq (Trial.region e (F α)) (v.plan.step α).hub (e (F α).item.hub)
      (plan z e D v α) (lower e (F α)) (F α).item.len y
      (Trial.localize e (z.step α).good).hub
    rw [Locus.budget_step _ _ _ α,h.price_step α,Locus.fee]
    unfold tax at u ⊢
    have b : (∑ j, plan z e D v α.val j) = - z.budget e D α.val := ih (Nat.le_of_succ_le d)
    omega

theorem final_price : (∑ j, plan z e D v k j) = ∑ j, z.prices e k j := by
  rw [h.sum_price le_rfl,h.candidate.tight,score_eq]
  simp [cost]

theorem fan_unit (α : Fin k) : IsUnit (Reform.localFan v α).det :=
  Polar.fan_unit (h.correct.valid α).unit

theorem fan_filtered (α : Fin k) :
    Preserves (plan z e D v α) (plan z e D v α) (fanAt v α) :=
  (h.correct.valid α).compatible.preserves

theorem contact_alt (t : ℕ) : Alt (Reform.contactAt v t) := by
  unfold Reform.contactAt Table.inBasis
  apply Star.alt_of_quad
  intro x
  rw [←mulVec_mulVec,←mulVec_mulVec,dotProduct_mulVec,←mulVec_transpose,
    transpose_transpose,Star.alternating (alt_neg h.pivot.alt)]

theorem pre_iso (α : Fin k) : Iso (pre z e v α) :=
  (slide_iso (diagonal_alt _ (h.contact_alt α))).mul (basis_iso (h.correct.unit α.isLt.le))

theorem stage_iso (d : t ≤ k) : Iso (stageMap z e D v t d) :=
  combine_iso (z.rotates e d).toIso
    ((slide_iso (diagonal_alt _ (h.contact_alt t))).mul (basis_iso (h.correct.unit d))) _

theorem current_step (α : Fin k) :
    current z e v (α.val+1) = fanAt v α * pre z e v α := by
  rw [current,pre,fanAt,Reform.contact_step,Reform.basis_step,
    diagonal_change (h.fan_grouped α),←Matrix.mul_assoc,basis_slide (h.fan_unit α),
    Matrix.mul_assoc,basis_mul]
  rfl

theorem step (α : Fin k) : stageMap z e D v (α.val+1) α.isLt =
    fanAt v α * beforeFan z e D v α := by
  rw [stageMap,h.current_step,beforeFan]
  simp only [combine,Matrix.mul_assoc]

theorem full_eq : fully v = screen (Reform.basisAt v k) v.matrix := by
  rw [fully,screen,basis_slide (h.correct.unit le_rfl)]
  rfl


end Run

end
end FastLDMI.Tier.Replay
