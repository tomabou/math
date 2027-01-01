import FastLDMI.Tier.Route.Sweep

/-! # Local test maps and the simultaneous chart from a global optimum -/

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

open Material
variable {G : Sq K (m+n)} {Z : Grid (Fin m) (Fin n) K} {w₀ u₀ : Fin n}
  {Z₀ : Square K m k} {B : Matrix V V K}


def correction (e : V ≃ Fin m) (s : Traverse.Entry V K) (G : Sq K (m+n)) :=
  slide (-Trial.subcore (Trial.region e s) G)

theorem confined_correction (e : V ≃ Fin m) (s : Traverse.Entry V K) (G : Sq K (m+n)) :
    Trial.Confined (lift (Trial.region e s)) (correction e s G) := by
  apply confined_slide
  apply Trial.Supported.minus
  intro i j n
  by_contra t
  exact n (if_neg t)

theorem correction_preserves {p : Fin m → ℤ} (a : Alt (Pending.decode G))
    (u : Sectional.Allowed (Trial.region e s) p (Frontier.core (Pending.decode G))) :
    Preserves p p (correction e s G) :=
  slide_preserves (alt_neg (Trial.clip_alt _ (core_alt a))) u.kept.neg

theorem correction_rotates (e : V ≃ Fin m) (s : Traverse.Entry V K) (a : Alt (Pending.decode G)) :
    Rotates (correction e s G) :=
  counted (slide_count (alt_neg (Trial.clip_alt _ (core_alt a))))

namespace Step
variable (z : Step policy x s y)
include z

theorem correction_along (v : Filtered y e G) :
    Along (lower e s) (e s.item.hub) (lower e s) (e s.item.hub) s.item.len (correction e s G) := by
  have p := z.high v
  rw [z.upper_eq] at p
  exact ⟨correction_preserves v.alt (z.low v),
    correction_preserves v.alt (p.congr fun _ w => (extend_eq w _ _).symm)⟩

end Step

namespace Locus
variable (z : Locus policy F)

theorem probe_eq (e : V ≃ Fin m) (α : Fin k) (Z : Square K m k) :
    z.probe e α Z = correction e (F α) Z * z.subentry e α := by
  rw [probe,subentry,←Matrix.mul_assoc]
  rfl

def Eligible (e : V ≃ Fin m) (D : Finset (Fin m)) :=
  Balanced e F D ∧ Level (z.entry e k le_rfl * graph D 0) (z.prices e k) (z.budget e D k)

theorem local_test (u : z.Eligible e D) (α : Fin k)
    (v : Filtered (z.stage (α.val+1)) e Z₀) :
    ∃ J b, Attained (z.probe e α Z₀ * graph (Trial.restricted e (F α) D) 0)
      (lower e (F α)) (e (F α).item.hub) (F α).item.len J b := by
  have m := z.step α
  have s := correction_preserves v.alt (m.low v)
  have p := correction_preserves v.alt (m.high v)
  have c := z.belowAt u.1 α
  have a := (z.rotates e (t:=α.val+1) α.isLt).toIso.map (coord_plane D)
  have y := c.map a s
  have r := (z.attainedAt u.1 u.2 (t:=α.val+1) α.isLt).forward (z.ceiling u.1 _) a p
  change Level _ (z.prices e (α.val+1)) _ at r
  rw [← Matrix.mul_assoc,z.upper_price e α,z.budget_step e D α] at r
  rw [← Matrix.mul_assoc] at y
  obtain ⟨h,d⟩ := z.current e α
  have w := confined_correction e (F α) Z₀
  have t := confined_split w
  have l : part (lift (Trial.region e (F α)))
      (correction e (F α) Z₀ * z.entry e (α.val+1) α.isLt) = z.probe e α Z₀ := by
    rw [part_mul t h,confined_eq.mp w,d,subentry,←Matrix.mul_assoc]
    rfl
  have k := (correction_rotates e (F α) v.alt).mul (z.nested e α)
  rw [←z.probe_eq] at k
  rw [restricted_eq,←l]
  apply gain (t.mul h) (by rw [l]; exact k.toIso) _ m.positive y r
  rw [l]
  exact k.parity (coord_plane _) ((graph_shows ..).even (coord_plane _) (u.1 α))

end Locus


end
end FastLDMI.Tier.Route
