import FastLDMI.Tier.Replay.Row

/-!
# Restoration after the root projection

A single upward induction leaves an unspecified alternating correction
at the top of each event. The root projection removes the last
correction. Descending restores the actual filtrations and contact
prices on every earlier event.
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


theorem before_mod (α : Fin k)
    (a : ModSlide (plan z e D v α) (z.prices e α)
      (stageMap z e D v α.val α.isLt.le)) :
    ModSlide (plan z e D v α) (oldPrice e F α) (beforeFan z e D v α) := by
  rw [partial_step]
  exact (a.slide (enter_alt _ _ (h.contact_alt α))).right ((z.step α).filter e).inv

theorem upward (d : t ≤ k) :
    ModSlide (plan z e D v t) (z.prices e t) (stageMap z e D v t d) := by
  induction t with
  | zero =>
    rw [stageMap,Locus.entry,current,Reform.basis_zero,basis_one,Matrix.mul_one,combine]
    exact ((ModSlide.of_preserves (turn_preserves K (z.prices e 0) D)).slide
      (diagonal_alt _ (h.contact_alt 0))).right (z.stored_filter e).inv
  | succ t ih =>
    let α : Fin k := ⟨t,d⟩
    have a := h.before_mod α (ih (Nat.le_of_succ_le d))
    have b := a.left (h.correct.valid α).compatible
    have p := (h.stage_grouped α.isLt).split (scope_fixed z e α)
    rw [h.price_step α,z.upper_price e α]
    apply p.patch (h.correct.center z.ordered h.answers α)
      (Trial.localize e (z.step α).good).hub (h.growth α a)
    rw [h.step]
    exact b

theorem entered (α : Fin k) :
    Growth (inside e F α) (plan z e D v α) (v.plan.step α).hub (oldPrice e F α)
      (e (F α).item.hub) (F α).item.len (stageMap z e D v (α.val+1) α.isLt) :=
  h.growth α (h.before_mod α (h.upward α.isLt.le))

theorem no_correction (α : Fin k)
    (t : Preserves (plan z e D v (α.val+1)) (z.prices e (α.val+1))
      (stageMap z e D v (α.val+1) α.isLt)) :
    Preserves (plan z e D v α) (oldPrice e F α)
      (stageMap z e D v (α.val+1) α.isLt) := by
  have p := (h.stage_grouped α.isLt).split (scope_fixed z e α)
  rw [h.price_step α,z.upper_price e α] at t
  exact p.unpatch (h.correct.center z.ordered h.answers α)
    (Trial.localize e (z.step α).good).hub (h.entered α) (z.step α).positive.le t

theorem through (α : Fin k)
    (t : Preserves (plan z e D v (α.val+1)) (z.prices e (α.val+1))
      (stageMap z e D v (α.val+1) α.isLt)) :
    Preserves (plan z e D v α) (z.prices e α) (stageMap z e D v α.val α.isLt.le) ∧
    Respects (-(plan z e D v α)) (plan z e D v α) (feeAt z e v α) := by
  have x := h.no_correction α t
  rw [h.step,partial_step] at x
  have g := Preserves.right x (h.fan_filtered α) rfl
  have w := Preserves.left g ((z.step α).filter e).inv rfl
  exact Sectional.Between.remove (stage_between _ _ _ _) (h.stage_grouped α.isLt.le)
    (h.stage_iso α.isLt.le) w

theorem full_mod : ModSlide (plan z e D v k) (z.prices e k) (fullMap z e B D v) := by
  rw [full_step]
  exact ((h.upward le_rfl).slide (remainder_alt _ (h.contact_alt k))).right
    h.candidate.root_price.inv

theorem full_price : Preserves (plan z e D v k) (z.prices e k) (fullMap z e B D v) := by
  apply h.full_mod.horizontal _ h.final_price
  have p : Iso (rootmap z e B) :=
    h.candidate.root_price.toIso.mul (z.rotates e (t:=k) le_rfl).toIso
  apply h.pivot.horizontal_map p (h.correct.unit le_rfl)
  rw [fullMap,combine_spec p,h.full_eq]

theorem top :
    Preserves (plan z e D v k) (z.prices e k) (stageMap z e D v k le_rfl) ∧
    Respects (-(plan z e D v k)) (plan z e D v k) (finish z e v) := by
  have w := h.full_price
  rw [full_step] at w
  have g := Preserves.left w h.candidate.root_price.inv rfl
  exact Sectional.Between.remove (last_between _ _ _) (h.stage_grouped le_rfl)
    (h.stage_iso le_rfl) g

theorem restored (d : t ≤ k) :
    Preserves (plan z e D v t) (z.prices e t) (stageMap z e D v t d) := by
  induction d using Nat.decreasingInduction with
  | self => exact h.top.1
  | of_succ n h₀ ih => exact (h.through ⟨n,h₀⟩ ih).1

theorem contact (α : Fin k) :
    Respects (-(plan z e D v α)) (plan z e D v α) (feeAt z e v α) :=
  (h.through α (h.restored α.isLt)).2

theorem endpoints (α : Fin k) :
    Preserves (plan z e D v α) (oldPrice e F α)
      (stageMap z e D v (α.val+1) α.isLt) :=
  h.no_correction α (h.restored α.isLt)


end Run

end
end FastLDMI.Tier.Replay
