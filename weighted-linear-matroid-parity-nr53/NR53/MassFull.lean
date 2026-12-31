import NR53.MassTags
import NR53.MassBalance

/-! Every emitted full transfer charges an actual change of large part. The same per-parent bound covers either direction, and the two sides together cost at most twice the potential decrease. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held.Online.Flex.Mass
open Finset Sweep
open Windows.Pending (span)
variable {F X : Type} [Field F] [DecidableEq F]
  {n m k i j h r s t w l : ℕ} {B A : Grid F}
  {b o : Bool} {z y : Frame F} {v : F} {q : Command F}
  {p u : Mem ℕ} {g : Mem Bool}
open Classical
variable {o₁ o₂ : Mem Bool} {S T : Finset ℕ}

def sentTo (n m : ℕ) (p u : Mem ℕ) (o : Bool) (r : ℕ) :=
  (sends n m p u o).filter (fun i => u i = r)

theorem send_parent (a : Nested n m p u) (x : i ∈ sentTo n m p u o r) :
    Large n u r ∧ ¬Retains n m p u r := by
  obtain ⟨y,t⟩ := mem_filter.mp x
  obtain ⟨h,c⟩ := send_iff.mp y
  cases o
  · have s : i = r := c.large.1.symm.trans t
    subst i
    exact ⟨c.2.1,c.2.2⟩
  have v := c.large
  have b := a.refines.large h v.2
  have g : Large n u r := by rw [← t];exact (large_congr (a.coarse.fixed i h)).mpr b
  refine ⟨g,fun w => ?_⟩
  have k := w.unique a.size a.refines a.marked h t v.2
  exact c.2.2 (t.trans (k.symm.trans v.1))

theorem send_levy (a : Nested n m p u) :
    (sentTo n m p u o r).card ≤ levy n m p u r := by
  by_cases d : (sentTo n m p u o r).Nonempty
  · obtain ⟨i,x⟩ := d
    rw [levy,ite_eq_left (send_parent a x)]
    cases o
    · have l : sentTo n m p u false r ⊆ {r} := by
        intro j h
        obtain ⟨e,t⟩ := mem_filter.mp h
        exact mem_singleton.mpr ((send_iff.mp e).2.large.1.symm.trans t)
      exact (card_le_card l).trans (by rw [card_singleton];exact le_max_left _ _)
    have l : sentTo n m p u true r ⊆ broad n p u r := by
      intro j h
      obtain ⟨e,t⟩ := mem_filter.mp h
      obtain ⟨v,k⟩ := send_iff.mp e
      exact broad_iff.mpr ⟨v,k.1,t,k.2.1⟩
    exact (card_le_card l).trans (le_max_right _ _)
  rw [not_nonempty_iff_eq_empty.mp d,card_empty];exact Nat.zero_le _

theorem send_count (a : Nested n m p u) :
    (sends n m p u o).card ≤ traffic n m p u := by
  have v : ∑ r ∈ reps n u, (sentTo n m p u o r).card = (sends n m p u o).card := by
    simpa only [sentTo,sum_const,smul_eq_mul,mul_one] using
      bucket (sends n m p u o) (reps n u) u (fun _ => 1)
        (fun _ h => rep a.coarse (send_iff.mp h).1)
  rw [← v]
  exact sum_le_sum (fun _ _ => send_levy a)

theorem bulk_pay (a : Nested n m p u) :
    bulks (sectionTape F t o n m p u) (n+n) ≤ 2*traffic n m p u := by
  rw [bulks,sectionTape,hits_join,two_mul]
  exact Nat.add_le_add ((bulk_limit a.toCrossing).trans (send_count a))
    ((bulk_limit a.toCrossing).trans (send_count a))

end NR53.Held.Online.Flex.Mass
