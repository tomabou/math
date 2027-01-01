import FastLDMI.Tier.Route.Locus

/-!
# Global score certificate before and after each contraction

Only the bottom coordinate pattern and the prices contribute to the
bound. The chosen local charts do not occur in this definition.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Route
open Polar Arbor Traverse Stream MM MM.Schur Polar.Frontier
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k j t u : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {F : Jobs V K k} {r : Axis V} {D : Finset (Fin m)}
  {X : Square K m k} {R : Rect K k m} {Y : Sq K m} {q : V → ℤ}
  {A : Polar.Change (Fin m) K} {v : Reform.Archive K k m}
  {policy : Policy} {x y : Traverse.State V K} {h i l : V}
  {w : Traverse.View V K} {d : ℤ} {a b c p : ℕ} {es : List (Traverse.Entry V K)}
  {α β : Fin k} {f g : Fin m}



open Sectional
variable {C : Fin m → Prop} {J : Finset V} {A₁ A₂ : Polar.Change (Fin m) K}


def Balanced (e : V ≃ Fin m) (F : Jobs V K k) (D : Finset (Fin m)) :=
  ∀ α, (within (Trial.region e (F α)) D).card % 2 = 0

theorem restricted_eq (e : V ≃ Fin m) (s : Traverse.Entry V K) (D : Finset (Fin m)) :
    Trial.restricted e s D = within (Trial.region e s) D := by
  ext i
  rw [Trial.mem_restricted,mem_within]
  rfl

namespace Locus
variable (z : Locus policy F)

def fee (e : V ≃ Fin m) (s : Traverse.Entry V K) :=
  tax (Trial.region e s) (e s.item.hub) s.item.len (lower e s)

def budget (e : V ≃ Fin m) (D : Finset (Fin m)) : ℕ → ℤ
  | 0 => score (z.prices e 0) D
  | j+1 => budget e D j + if h : j < k then fee e (F ⟨j,h⟩) else 0

theorem budget_step (e : V ≃ Fin m) (D : Finset (Fin m)) (α : Fin k) :
    z.budget e D (α.val+1) = z.budget e D α.val + fee e (F α) := by
  rw [budget,dif_pos α.isLt]

theorem upper_price (e : V ≃ Fin m) (α : Fin k) :
    z.prices e (α.val+1) =
      raised (Trial.region e (F α)) (e (F α).item.hub) (F α).item.len (lower e (F α)) :=
  (z.step α).upper_eq e

include z

theorem pairedAt (u : Balanced e F D) (α : Fin k) :
    Paired (Trial.region e (F α)) (z.entry e (α.val+1) α.isLt * graph D 0) := by
  obtain ⟨g,w⟩ := z.current e α
  apply paired g
  rw [w]
  exact (z.nested e α).parity (coord_plane _)
    ((graph_shows ..).even (coord_plane _) (u α))

theorem ceiling (u : Balanced e F D) (h : t ≤ k) :
    Under (z.entry e t h * graph D 0) (z.prices e t) (z.budget e D t) := by
  induction t with
  | zero =>
    rw [entry,budget]
    exact (graph_allowed _ _ _ (Respects.zero ..)).bound.map (coord_plane _) (z.stored_filter e)
  | succ t ih =>
    let α : Fin k := ⟨t,h⟩
    have y := (ih (Nat.le_of_succ_le h)).map ((z.rotates e _).toIso.map (coord_plane _))
      ((z.step α).filter e)
    rw [← Matrix.mul_assoc] at y
    rw [z.budget_step e D α,z.upper_price e α]
    exact increase y (z.pairedAt u α) _ (z.step α).positive.le

theorem belowAt (u : Balanced e F D) (α : Fin k) :
    Under (z.entry e (α.val+1) α.isLt * graph D 0) (lower e (F α)) (z.budget e D α.val) := by
  have y := (z.ceiling u α.isLt.le).map ((z.rotates e _).toIso.map (coord_plane _))
    ((z.step α).filter e)
  rw [← Matrix.mul_assoc] at y
  exact y

theorem returnAt (u : Balanced e F D) (α : Fin k)
    (t : Level (z.entry e (α.val+1) α.isLt * graph D 0)
      (z.prices e (α.val+1)) (z.budget e D (α.val+1))) :
    Level (z.entry e α.val α.isLt.le * graph D 0)
      (z.prices e α.val) (z.budget e D α.val) := by
  rw [z.budget_step e D α,z.upper_price e α] at t
  have y := Sectional.below (z.belowAt u α) (z.pairedAt u α) _ (z.step α).positive.le t
  apply back (z.ceiling u _) ((z.rotates e _).toIso.map (coord_plane _)) ((z.step α).filter e)
  rw [← Matrix.mul_assoc]
  exact y

theorem attainedAt (u : Balanced e F D)
    (w : Level (z.entry e k le_rfl * graph D 0) (z.prices e k) (z.budget e D k))
    (h : t ≤ k) :
    Level (z.entry e t h * graph D 0) (z.prices e t) (z.budget e D t) := by
  induction h using Nat.decreasingInduction with
  | self => exact w
  | of_succ x h ih => exact z.returnAt u ⟨x,h⟩ ih

end Locus

end
end FastLDMI.Tier.Route
