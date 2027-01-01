import FastLDMI.Tier.Replay.Price
import FastLDMI.Rebuild.Root

/-! # Interpreting the clipped observation in the global coordinate change -/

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


def inside (e : V ≃ Fin m) (F : Jobs V K k) (α : Fin k) :=
  Trial.region e (F α)

def localPrice (z : Locus policy F) (e : V ≃ Fin m) (D : Finset (Fin m))
    (v : Reform.Archive K k m) (α : Fin k) :=
  Sectional.extend (inside e F α) (plan z e D v α) (lower e (F α))

def oldPrice (e : V ≃ Fin m) (F : Jobs V K k) (α : Fin k) := lower e (F α)

def acting (z : Locus policy F) (e : V ≃ Fin m) (D : Finset (Fin m))
    (v : Reform.Archive K k m) (α : Fin k) (Z : Square K m k) :=
  part (lift (inside e F α)) (beforeFan z e D v α) * (correction e (F α) Z)⁻¹

def target (z : Locus policy F) (e : V ≃ Fin m) (v : Reform.Archive K k m) (α : Fin k) :=
  part (lift (inside e F α)) (pre z e v α)

def matrix (e : V ≃ Fin m) (F : Jobs V K k) (v : Reform.Archive K k m) (α : Fin k) :=
  part (inside e F α) (Reform.basisAt v α)

def chart (z : Locus policy F) (e : V ≃ Fin m) (D : Finset (Fin m))
    (α : Fin k) (Z : Square K m k) :=
  z.probe e α Z * graph (Trial.restricted e (F α) D) 0

def rowAt (R : Rect K k m) (v : Reform.Archive K k m) (α : Fin k) :=
  R α ᵥ* (Reform.basisAt v α)⁻¹

theorem projects_part {L : Sq K m} (w : Split (lift C) (lift C) A)
    (b : Split C C L) (t : Projects A L) :
    Projects (part (lift C) A) (part C L) := by
  intro x
  ext i
  change (part (lift C) A *ᵥ x) (inl i) = _
  by_cases d : C i
  · rw [w.part_mv _ (show lift C (inl i) from d),b.part_mv _ d]
    exact congrFun (t x) i
  rw [part_mv_out (show ¬lift C (inl i) from d),part_mv_out d]; rfl

namespace Run
variable (h : Run z r e B X D v R)
include h

theorem prior_split (α : Fin k) :
    Split (inside e F α) (inside e F α) (Reform.basisAt v α) :=
  ((h.basis_grouped α.isLt.le).coarser (coarser z e α)).split (scope_fixed ..)

theorem before_split (α : Fin k) :
    Split (lift (inside e F α)) (lift (inside e F α)) (beforeFan z e D v α) :=
  (h.before_grouped α).split (scope_fixed ..)

theorem pre_split (α : Fin k) :
    Split (lift (inside e F α)) (lift (inside e F α)) (pre z e v α) :=
  (h.pre_grouped α).split (scope_fixed ..)

theorem target_projects (α : Fin k) : Projects (target z e v α) (matrix e F v α) :=
  projects_part (h.pre_split α) (h.prior_split α) (pre_projects _ _ _ _)

theorem target_iso (α : Fin k) : Iso (target z e v α) :=
  (h.pre_split α).iso (h.pre_iso α)

theorem before_spec (α : Fin k) :
    part (lift (inside e F α)) (beforeFan z e D v α) * z.subentry e α =
      target z e v α * turn K (Trial.restricted e (F α) D) := by
  obtain ⟨p,u⟩ := z.current e α
  have y := congrArg (part (lift (inside e F α)))
    (combine_spec (z.rotates e (t:=α.val+1) α.isLt).toIso (pre z e v α) D)
  change part (lift (inside e F α)) (beforeFan z e D v α * z.entry e (α.val+1) α.isLt) = _ at y
  rw [part_mul (h.before_split α) p,part_mul (h.pre_split α) (split_turn _ _),part_turn] at y
  rw [restricted_eq,←u]
  exact y

theorem acting_spec {J : Finset (Fin m)} {b : Fin m}
    (u : Witness z e X D α Z₀ J b) :
    acting z e D v α Z₀ * z.probe e α Z₀ =
      target z e v α * turn K (Trial.restricted e (F α) D) := by
  rw [Route.Locus.probe_eq]
  rw [acting,Matrix.mul_assoc,←Matrix.mul_assoc (Route.correction e (F α) Z₀)⁻¹,
    nonsing_inv_mul _ u.prices.base.unit,Matrix.one_mul,h.before_spec]

theorem acting_mod {J : Finset (Fin m)} {b : Fin m}
    (u : Witness z e X D α Z₀ J b)
    (a : ModSlide (plan z e D v α) (oldPrice e F α) (beforeFan z e D v α)) :
    ModSlide (localPrice z e D v α) (oldPrice e F α) (acting z e D v α Z₀) :=
  ((h.before_split α).mod a (fun _ x => extend_eq x _ _) (fun _ _ => rfl)
    (fun _ x => extend_ne x _ _)).right u.prices.base.inv


end Run

end
end FastLDMI.Tier.Replay
