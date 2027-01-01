import FastLDMI.Tier.Replay.Scope
import FastLDMI.Tier.Limited.Through

/-! # The returned physical row chooses the adaptive hub and fan -/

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


theorem local_row (α : Fin k) : (matrix e F v α)⁻¹ᵀ *ᵥ R α = rowAt R v α := by
  rw [mulVec_transpose]
  apply (h.prior_split α).compare (h.correct.unit α.isLt.le)
  exact (h.answers α).support

theorem row_support (α : Fin k) (i : Fin m) (u : ¬inside e F α i) :
    rowAt R v α i = 0 := by
  change (∑ j, R α j * (Reform.basisAt v α)⁻¹ j i) = (0:K)
  refine sum_eq_zero fun j _ => ?_
  by_cases d : inside e F α j
  · rw [(h.prior_split α).inverse.left d u,mul_zero]
  rw [(h.answers α).support _ d,zero_mul]

theorem pivots (α : Fin k) :
    Pivots (localPrice z e D v α) (rowAt R v α) (v.plan.step α).hub := by
  obtain ⟨p,q⟩ := h.correct.pivot α
  refine ⟨p,fun i n => ?_⟩
  have d : inside e F α i := by
    by_contra u
    exact n (h.row_support _ _ u)
  have w : inside e F α (v.plan.step α).hub := h.correct.center z.ordered h.answers α
  rw [localPrice,extend_eq d,extend_eq w]
  exact q i n

theorem read {J : Finset (Fin m)} {b : Fin m}
    (u : Witness z e X D α Z₀ J b)
    (a : ModSlide (plan z e D v α) (oldPrice e F α) (beforeFan z e D v α)) :
    ∃ c : K, c ≠ 0 ∧ rowAt R v α =
      c • zBlock (straight (chart z e D α Z₀) J * (acting z e D v α Z₀)⁻¹) b := by
  obtain ⟨T,d⟩ := u.ready.shadow
  have p : ∀ i ∈ Trial.restricted e (F α) D, Trial.region e (F α) i := by
    rw [restricted_eq]
    exact within_scope _ _
  rw [←h.local_row α]
  exact (h.answers α).direct d p u.ready.iso u.cert.1 u.cert.2.1
    (h.acting_mod u a).iso (h.target_iso α) (h.target_projects α) (h.acting_spec u)

theorem normalized {J : Finset (Fin m)} {b : Fin m}
    (u : Witness z e X D α Z₀ J b)
    (a : ModSlide (plan z e D v α) (oldPrice e F α) (beforeFan z e D v α)) :
    ModAlong (localPrice z e D v α) (v.plan.step α).hub (oldPrice e F α)
      (e (F α).item.hub) (F α).item.len (fanAt v α * acting z e D v α Z₀) := by
  obtain ⟨c,n,w⟩ := h.read u a
  have p := h.pivots α
  rw [w] at p
  have y : Sends (acting z e D v α Z₀) (chart z e D α Z₀) :=
    sends_pivot (h.target_projects α) (h.target_iso α) (h.acting_spec u)
  have d : Sends (straight (chart z e D α Z₀) J) (chart z e D α Z₀) :=
    straight_graph u.cert.1 (u.ready.iso.map (coord_plane _))
  have t := ModSlide.hub u.cert.2.2 (z.step α).positive.le d (h.acting_mod u a) y
    ((Pivots.scale n).mp p)
  have m := h.correct.row α
  let k := (v.plan.step α).hub
  change (v.plan.step α).norm = trimFan (plan z e D v α) k (F α).item.len
    (divided k (rowAt R v α)) at m
  have b : inside e F α k := h.correct.center z.ordered h.answers α
  have y : plan z e D v α k = localPrice z e D v α k := by rw [localPrice,extend_eq b]
  have r (j : Fin _) (d : divided k (rowAt R v α) j ≠ 0) :
      plan z e D v α j = localPrice z e D v α j := by
    have e₁ : inside e F α j := by
      by_contra z₁
      exact d (by simp [divided,h.row_support α j z₁])
    rw [localPrice,extend_eq e₁]
  rw [trim_eq y r,w,divided_scale n] at m
  rw [fanAt,Reform.localFan,m]
  exact t.trim (z.step α).positive.le

theorem growth (α : Fin k)
    (a : ModSlide (plan z e D v α) (oldPrice e F α) (beforeFan z e D v α)) :
    Growth (inside e F α) (plan z e D v α) (v.plan.step α).hub (oldPrice e F α)
      (e (F α).item.hub) (F α).item.len (stageMap z e D v (α.val+1) α.isLt) := by
  obtain ⟨Z,J,b,u⟩ := h.candidate.witness α
  have t := adapt_right (h.normalized u a) u.prices
  have p : Trial.Confined (lift (inside e F α)) (fanAt v α) := confined_basis (h.local_fan α) (h.fan_unit α)
  rw [Growth,h.step,part_mul (confined_split p) (h.before_split α),confined_eq.mp p]
  rw [acting,Matrix.mul_assoc,Matrix.mul_assoc,nonsing_inv_mul _ u.prices.base.unit,
    Matrix.mul_one] at t
  exact t


end Run

end
end FastLDMI.Tier.Replay
