import FastLDMI.Tier.Replay.Restore

/-!
# Interface for a single physical piece

The first-contact table is read only between distinct children of
the active component. Within a child no contact from this event
is written. The formulas are stated here at the original dimension.
-/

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


theorem first (α : Fin k) (a : inside e F α f) (b : inside e F α g)
    (u : z.group e α f ≠ z.group e α g) :
    feeAt z e v α f g = v.log.contacts f g := by
  rw [feeAt,Sectional.enter,Matrix.sub_apply,diagonal_in (z.together a b),diagonal_out u,sub_zero]
  exact (z.first h.correct h.pivot.alt h.answers a b u).symm

theorem exterior (u : z.group e k f ≠ z.group e k g) :
    finish z e v f g = v.log.contacts f g := by
  rw [finish,remainder,Matrix.sub_apply,diagonal_out u,sub_zero]
  exact (z.last h.correct h.pivot.alt h.answers u).symm

omit h in
theorem scope_join (z : Locus policy F) (e : V ≃ Fin m) (α : Fin k)
    (u : z.group e α f ≠ z.group e α g)
    (p : z.group e (α.val+1) f = z.group e (α.val+1) g) :
    inside e F α f ∧ inside e F α g := by
  have y := scope_fixed z e α p
  by_cases a : inside e F α f
  · exact ⟨a,y.mp a⟩
  have b : ¬inside e F α g := mt y.mpr a
  exact (u (((z.step α).outside a).1.trans
    (p.trans ((z.step α).outside b).1.symm))).elim

omit h in
theorem fee_support (z : Locus policy F) (e : V ≃ Fin m) (v : Reform.Archive K k m) (α : Fin k) :
    Trial.Supported (inside e F α) (feeAt z e v α) := by
  intro i j n
  have d : z.group e α i ≠ z.group e α j := fun y => n (stage_between z e v α _ _ y)
  have t : z.group e (α.val+1) i = z.group e (α.val+1) j := by
    by_contra p
    exact n (by rw [feeAt,Sectional.enter,Matrix.sub_apply,diagonal_out p,diagonal_out d,sub_zero])
  exact scope_join z e α d t

theorem local_path (α : Fin k) :
    Along (localPrice z e D v α) (v.plan.step α).hub (oldPrice e F α)
      (e (F α).item.hub) (F α).item.len
      (part (lift (inside e F α)) (stageMap z e D v (α.val+1) α.isLt)) := by
  have w := h.restored (t:=α.val+1) α.isLt
  rw [h.price_step α,z.upper_price e α] at w
  have p := (h.stage_grouped α.isLt).split (scope_fixed z e α)
  apply ModAlong.restore (h.entered α) (z.step α).positive.le
  exact p.preserves w (grow_inside _ _ _ _ _) (fun _ y => (extend_eq y _ _).symm)
    (grow_away (C:=inside e F α) (h.correct.center z.ordered h.answers α)
      (Trial.localize e (z.step α).good).hub _ _ _)

theorem intertwines (α : Fin k) :
    stageMap z e D v (α.val+1) α.isLt * motion e (F α) =
      fuse (v.plan.step α).hub (v.plan.step α).norm (feeAt z e v α) *
        stageMap z e D v α.val α.isLt.le := by
  have u := (motion_rotate e (z.step α).good).unit
  rw [h.step,partial_step,Matrix.mul_assoc,Matrix.mul_assoc,
    nonsing_inv_mul _ u,Matrix.mul_one]
  rw [fuse,Matrix.mul_assoc,fanAt,Reform.localFan]

theorem starts :
    stageMap z e D v 0 (Nat.zero_le _) =
      slide (diagonal (z.group e 0) (-v.matrix)) * turn K D * (slide (z.stored e))⁻¹ := by
  rw [stageMap,combine,Locus.entry,current,Reform.basis_zero,basis_one,Reform.contact_zero,
    Matrix.mul_one]

theorem ends :
    fullMap z e B D v * slide (Stream.root e B) =
      slide (finish z e v) * stageMap z e D v k le_rfl := by
  rw [full_step,Matrix.mul_assoc,nonsing_inv_mul _ h.candidate.root_price.unit,Matrix.mul_one]


end Run

end
end FastLDMI.Tier.Replay
