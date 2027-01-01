import FastLDMI.HI.Border
import FastLDMI.HI.Dual

/-!
# Preserving the price inequalities during an insertion

Corrections can introduce an edge only in a row having the same inactive
cut memberships and the same price as the retired entrance. This is why
the proof works for contact cancellation in every characteristic.
-/
namespace FastLDMI.HI
open LDMI Finset

variable {U K : Type} [DecidableEq U] [Field K]
variable {A : Mat U K} {H : Finset U} {b r c g x y : U}
variable {L : CutList U} {p : U → ℤ}

def Clear (L : CutList U) (x : U) := ∀ e ∈ L, x ∉ e.1

omit [DecidableEq U] in
theorem Clear.tail {s : Finset U × ℕ} (h : Clear (s::L) x) : Clear L x :=
  fun e he => h e (List.mem_cons_of_mem _ he)

theorem Clear.eq (hx : Clear L x) (hy : Clear L y) (z : U) :
    CutList.dist L x z = CutList.dist L y z := by
  unfold CutList.dist
  congr 1
  apply List.map_congr_left
  intro e he
  simp [hx e he,hy e he]

theorem Clear.zero (hx : Clear L x) (hy : Clear L y) : CutList.dist L x y = 0 := by
  rw [hx.eq hy]
  simp [CutList.dist]

theorem dist_swap (L : CutList U) (x y : U) :
    CutList.dist L x y = CutList.dist L y x := by
  unfold CutList.dist
  simp_rw [@iff_comm (x ∈ _) (y ∈ _)]

def revised (p : U → ℤ) (b r g x : U) : ℤ :=
  if x = b then p g else if x = r then -p g else p x

theorem revised_old (xb : x ≠ b) (xr : x ≠ r) :
    revised p b r g x = p x := by rw [revised,if_neg xb,if_neg xr]

structure GoodInsert (A : Mat U K) (H : Finset U) (b r c g : U)
    (L : CutList U) (p : U → ℤ) : Prop extends Insertion A H b r c g where
  safe : ∀ x y, Edge A x y → CutList.dist L x y ≤ p x + p y
  fresh_bud : Clear L b
  fresh_tip : Clear L r
  equal : ∀ x ∈ H, Edge A c x → p x = p g ∧ Clear L x

namespace GoodInsert
variable (h : GoodInsert A H b r c g L p)
include h

theorem plain : Clear L g := (h.equal g h.inner h.cross).2

theorem across (xb : x ≠ b) (xr : x ≠ r) (yb : y ≠ b) (yr : y ≠ r)
    (hx : x ∈ H) (hy : y ∉ H) (e : Edge (insertPair A H b r c g) x y) :
    CutList.dist L x y ≤ p x + p y := by
  by_cases a : Edge A x y
  · exact h.safe _ _ a
  have old : A x y = 0 := not_not.mp a
  rw [Edge,h.toInsertion.corrected xb xr yb yr hx hy,old] at e
  have hx' : Edge A c x := fun bad => e (by simp [bad])
  have hy' : Edge A g y := fun bad => e (by simp [bad])
  obtain ⟨eq,free⟩ := h.equal x hx hx'
  rw [eq,free.eq h.plain]
  exact h.safe _ _ hy'

theorem normal (xb : x ≠ b) (xr : x ≠ r) (yb : y ≠ b) (yr : y ≠ r)
    (e : Edge (insertPair A H b r c g) x y) :
    CutList.dist L x y ≤ p x + p y := by
  by_cases u : x ∈ H ↔ y ∈ H
  · apply h.safe
    rwa [Edge,h.toInsertion.unchanged xb xr yb yr u] at e
  by_cases hx : x ∈ H
  · exact h.across xb xr yb yr hx (by grind) e
  rw [dist_swap,add_comm]
  exact h.across yb yr xb xr (by grind) hx (h.toInsertion.after_alt.flip e)

theorem new_bud (yb : y ≠ b) (yr : y ≠ r) (e : Edge (insertPair A H b r c g) b y) :
    CutList.dist L b y ≤ p g + p y := by
  rw [Edge,h.toInsertion.bud_row yb yr] at e
  have hy : Edge A g y := fun bad => e (by simp [bad])
  rw [h.fresh_bud.eq h.plain]
  exact h.safe _ _ hy

theorem new_tip (yb : y ≠ b) (yr : y ≠ r) (e : Edge (insertPair A H b r c g) r y) :
    CutList.dist L r y ≤ -p g + p y := by
  rw [Edge,h.toInsertion.tip_row yb yr] at e
  have hy : Edge A c y := fun bad => e (by simp [bad])
  have mem : y ∈ H := by by_contra bad; exact e (if_neg bad)
  obtain ⟨eq,free⟩ := h.equal y mem hy
  rw [eq,h.fresh_tip.zero free,neg_add_cancel]

theorem lower (e : Edge (insertPair A H b r c g) x y) :
    CutList.dist L x y ≤ revised p b r g x + revised p b r g y := by
  have nb := h.distinct.symm
  have alt := h.toInsertion.after_alt
  have ne := alt.ne e
  by_cases xb : x = b
  · subst x
    by_cases yr : y = r
    · subst y
      simp [revised,nb,h.fresh_bud.zero h.fresh_tip]
    rw [revised_old ne.symm yr]
    simpa [revised] using h.new_bud ne.symm yr e
  by_cases xr : x = r
  · subst x
    by_cases yb : y = b
    · subst y
      simp [revised,nb,h.fresh_tip.zero h.fresh_bud]
    rw [revised_old yb ne.symm]
    simpa [revised,nb] using h.new_tip yb ne.symm e
  rw [revised_old xb xr]
  by_cases yb : y = b
  · subst y
    rw [dist_swap,add_comm]
    simpa [revised] using h.new_bud xb xr (alt.flip e)
  by_cases yr : y = r
  · subst y
    rw [dist_swap,add_comm]
    simpa [revised,nb] using h.new_tip xb xr (alt.flip e)
  rw [revised_old yb yr]
  exact h.normal xb xr yb yr e

end GoodInsert
end FastLDMI.HI
