import FastLDMI.TimeSplit.Zones

/-!
# Charging repeated panel touches to the first position

A zone pays individually for its first panel. In any later panel
it occupies the first column, where at most s zones can be live.
-/

namespace FastLDMI.TimeSplit

open MM MM.Schur Matrix
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n p m b : ℕ} {d : Bank}
open Finset
variable {s k r H : ℕ} {Z : Zones k p}

def arrivals (Z : Zones k p) (s g : ℕ) :=
  (touched Z s g).filter fun i => ∀ a : Fin g, i ∉ touched Z s a.val

theorem arrivals_disjoint (Z : Zones k p) (s : ℕ) {a b : ℕ} (h : a < b) :
    Disjoint (arrivals Z s a) (arrivals Z s b) := by
  rw [disjoint_left]
  intro i f g
  exact (mem_filter.mp g).2 ⟨a,h⟩ (mem_filter.mp f).1

theorem arrivals_total (Z : Zones k p) (s : ℕ) :
    ∑ g : Fin (blocks p s), (arrivals Z s g.val).card ≤ k := by
  rw [← card_biUnion]
  · exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  intro a _ b _ n
  rcases lt_or_gt_of_ne n with h|h
  · exact arrivals_disjoint _ _ h
  · exact (arrivals_disjoint _ _ h).symm

theorem at_boundary (c : Zones.Convex Z) {g : ℕ} (h : s*g < p)
    {i : Fin k} (t : i ∈ touched Z s g) (a : i ∉ arrivals Z s g) :
    Z i ⟨s*g,h⟩ := by
  simp only [arrivals,mem_filter,t,true_and,not_forall,not_not] at a
  obtain ⟨j,v⟩ := a
  obtain ⟨u,r,b⟩ := hit_iff.mp v
  obtain ⟨w,q,d⟩ := hit_iff.mp t
  refine c i _ _ _ ?_ ?_ b d
  · change s*j.val+u.val ≤ s*g
    have h' := Nat.mul_le_mul_left s j.isLt
    rw [Nat.mul_succ] at h'
    omega
  · exact Nat.le_add_right _ _

theorem touched_card (c : Zones.Convex Z) (e : Zones.Bounded Z s) (g : ℕ) :
    (touched Z s g).card ≤ (arrivals Z s g).card + s := by
  by_cases h : s*g < p
  · let j : Fin p := ⟨s*g,h⟩
    have inc : touched Z s g ⊆ arrivals Z s g ∪ mask (fun i => Z i j) := by
      intro i t
      by_cases a : i ∈ arrivals Z s g
      · exact mem_union_left _ a
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,at_boundary c h t a⟩)
    exact (card_le_card inc).trans ((card_union_le _ _).trans (Nat.add_le_add_left (e j) _))
  · have z : touched Z s g = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i t
      obtain ⟨j,r,_⟩ := hit_iff.mp t
      omega
    rw [z,card_empty]
    exact Nat.zero_le _

theorem touched_total (c : Zones.Convex Z) (e : Zones.Bounded Z s) :
    ∑ g : Fin (blocks p s), (touched Z s g.val).card ≤ k+p+s := by
  calc
    _ ≤ ∑ g : Fin (blocks p s), ((arrivals Z s g.val).card+s) :=
      sum_le_sum (fun _ _ => touched_card c e _)
    _ = ∑ g : Fin (blocks p s), (arrivals Z s g.val).card + blocks p s * s := by
      simp [sum_add_distrib]
    _ ≤ _ := by have := arrivals_total Z s; have := blocks_le p s; omega

end
end FastLDMI.TimeSplit
