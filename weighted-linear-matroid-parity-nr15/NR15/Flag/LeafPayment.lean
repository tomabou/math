import NR15.Flag.LeafBank

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held.Online.Flex.Mass.Leaf
open Finset Sweep
open Windows.Pending (span)
variable {F X : Type} [Field F] [DecidableEq F]
  {n m k i j h r s t w l : ℕ} {B A : Grid F}
  {b o : Bool} {z y : Frame F} {v : F} {q : Command F}
  {p u : Mem ℕ} {g f e : Mem Bool}
open Classical
variable {o₁ o₂ : Mem Bool} {S T : Finset ℕ}

theorem send_parent (a : Crossing n m p u) (x : i ∈ sentTo n m p u o r) :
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

theorem send_levy (a : Crossing n m p u) :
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

theorem send_count (a : Crossing n m p u) :
    (sends n m p u o).card ≤ traffic n m p u := by
  have v : ∑ r ∈ reps n u, (sentTo n m p u o r).card = (sends n m p u o).card := by
    simpa only [sentTo,sum_const,smul_eq_mul,mul_one] using
      bucket (sends n m p u o) (reps n u) u (fun _ => 1)
        (fun _ h => rep a.coarse (send_iff.mp h).1)
  rw [← v]
  exact sum_le_sum (fun _ _ => send_levy a)

theorem bulk_pay (a : Crossing n m p u) :
    bulks (sectionTape F t o n m p u) (n+n) ≤ 2*traffic n m p u := by
  rw [bulks,sectionTape,hits_join,two_mul]
  exact Nat.add_le_add ((bulk_limit a).trans (send_count a))
    ((bulk_limit a).trans (send_count a))


section
variable {a' : Mem Bool} {Q S : Tape F} {p' : Mem ℕ}

structure Payment (n m : ℕ) (p u : Mem ℕ) (g f e : Mem Bool) (Q : Tape F) (k : ℕ) : Prop where
  full : 2 * bank n m u g e + bulks Q k ≤ 2 * bank n m p g f
  each : ∀ b, coins n (span m n b) u g + localCount Q k b ≤ coins n (span m n b) p g

theorem Payment.join (x : Payment n m p u g f e Q k) (y : Payment n m u p' g e a' S j) :
    Payment n m p p' g f a' (stitch Q k S) (k+j) := by
  constructor
  · rw [bulks,hits_join]
    have a := x.full
    have d := y.full
    unfold bulks at a d
    omega
  intro b
  rw [localCount,hits_join]
  have a := x.each b
  have d := y.each b
  unfold localCount at a d
  omega

theorem Payment.transfer (x : Payment n m p u g f e S k) (a : Agrees Q S k) :
    Payment n m p u g f e Q k := by
  constructor
  · rw [a.bulks];exact x.full
  intro b
  rw [localCount,a.hits];exact x.each b

theorem unchanged_debit (h : ∀ i < k, 2 ≤ tag (Q i)) : Payment n m p p g f f Q k := by
  constructor
  · have e : bulks Q k = 0 := idle_hits _ (fun i x => by have := h i x;omega)
    rw [e,Nat.add_zero]
  intro b
  have e : localCount Q k b = 0 := idle_hits _ (fun i x w => by have := h i x;have := w.1;omega)
  rw [e,Nat.add_zero]

theorem merge_debit (a : Nested n m p u) (w : Wooded n m u) (v : Side n p u g true) :
    Payment n m p u g f f (sectionTape F t true n m p u) (n+n) := by
  have r (b : Bool) := pair_pay (F:=F) (t:=t) (b:=b) a.toCrossing v
  simp only [landing,basisOf, ↓reduceIte] at r
  refine ⟨?_,r⟩
  have h := combine (f:=f) a w v
  have e := bulk_pay (F:=F) (t:=t) (o:=true) a.toCrossing
  omega

theorem open_debit (a : Crossing n m p u) (w : Wooded n m u) (v : Side n p u g false)
    (π : Pivot n m p u f) (c : Stop n p u g f e) :
    Payment n m u p g e f (sectionTape F t false n m p u) (n+n) := by
  have r (b : Bool) := pair_pay (F:=F) (t:=t) (b:=b) a v
  simp only [landing,basisOf, ↓reduceIte, Bool.false_eq_true] at r
  refine ⟨?_,r⟩
  have h := Leaf.split a w v π c
  have e := bulk_pay (F:=F) (t:=t) (o:=false) a
  omega

end

end NR53.Held.Online.Flex.Mass.Leaf
