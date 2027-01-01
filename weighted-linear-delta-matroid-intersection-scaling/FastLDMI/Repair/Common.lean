import FastLDMI.Redo.Main

/-!
# A simultaneous nonzero witness from prescribed vanishing sums

For the inclusion-exclusion argument it suffices to know the joint sums
on the nonempty sets of failed tests. This proof works in every
characteristic and uses no division by an integer.
-/
open Finset LDMI
namespace FastLDMI.Repair
open scoped Classical
noncomputable section
variable {R A T : Type} [AddCommGroup R] {c : T → R} {I : Finset A}
  {t : Finset T} {bad : A → T → Prop}

def require (t : Finset T) (J : Finset A) (bad : A → T → Prop) :=
  t.filter fun x => ∀ a ∈ J, bad a x

def avoid (t : Finset T) (I : Finset A) (bad : A → T → Prop) :=
  t.filter fun x => ∀ a ∈ I, ¬ bad a x

theorem erase_failures
    (h : ∀ J ⊆ I, J.Nonempty → ∑ x ∈ require t J bad, c x = 0) :
    ∑ x ∈ avoid t I bad, c x = ∑ x ∈ t, c x := by
  induction I using Finset.induction_on generalizing t with
  | empty => simp [avoid]
  | @insert a I e ih =>
    let p := fun x => bad a x
    have s : avoid t (insert a I) bad = avoid (t.filter fun x => ¬p x) I bad := by
      ext; simp [avoid,p,and_assoc]
    have v (J : Finset A) :
        require (t.filter p) J bad = require t (insert a J) bad := by
      ext; simp [require,p,and_assoc]
    have w (J : Finset A) :
        require (t.filter (fun x => ¬p x)) J bad =
          (require t J bad).filter (fun x => ¬p x) := by
      ext; simp [require,and_assoc,and_comm]
    have l (J : Finset A) (b : J ⊆ I) : ∑ x ∈ (require t J bad).filter p, c x = 0 := by
      have u : (require t J bad).filter p = require (t.filter p) J bad := by
        ext; simp [require,and_assoc,and_comm]
      rw [u,v]
      exact h _ (insert_subset_insert a b) (insert_nonempty ..)
    have z : ∑ x ∈ t.filter p, c x = 0 := by
      simpa [require] using l ∅ (empty_subset _)
    rw [s,ih]
    · have y := sum_filter_add_sum_filter_not t p c
      rwa [z,zero_add] at y
    intro J b n
    rw [w]
    have y := sum_filter_add_sum_filter_not (require t J bad) p c
    rw [l J b,zero_add,h _ (b.trans (subset_insert ..)) n] at y
    exact y

theorem simultaneous (z : ∑ x ∈ t, c x ≠ 0)
    (h : ∀ J ⊆ I, J.Nonempty → ∑ x ∈ require t J bad, c x = 0) :
    ∃ x ∈ t, c x ≠ 0 ∧ ∀ a ∈ I, ¬bad a x := by
  rw [← erase_failures h] at z
  obtain ⟨x,m,n⟩ := exists_ne_zero_of_sum_ne_zero z
  exact ⟨x,(mem_filter.mp m).1,n,(mem_filter.mp m).2⟩

end
end FastLDMI.Repair
