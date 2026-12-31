import NR53.PeelTraverse

/-! Every successful seven-record rewrite in the old storage estimate discards a two-axis record in the new pass. The proof includes invalid masks outside the active range. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Reduce.Peel
open Wedge Spin Spin.Fold Replace
variable {F : Type} [Field F] {I : Type*} {n k i o : ℕ}
  {t u : Replace.Packet F} {a b : Slip F (Fin n)} {xs ys : List (Slip F (Fin n))}
open scoped Classical
variable {x y : Item F}
variable [DecidableEq F] {X : Type} {ι : Type*} {T : ι → ℝ}
  {j l p : ℕ} {μ : Fin n → Fin n} {π : Fin n → ℤ} {c h : Fin n}
open Finset Phys.Reader.Collect

theorem picks (h : masks (Duo.area x) (Duo.both x.1.1 j) n)
    (l : k ≤ n) : pick x k = if j < k then j else x.1.1 := by
  induction k with
  | zero => simp [pick,scan]
  | succ k ih =>
    change jump x k (pick x k) = _
    have a := (masks_ok _ _ _).mp h ⟨k,l⟩
    change Duo.area x k = Duo.both x.1.1 j k at a
    rw [jump,a,ih (Nat.le_of_succ_le l)]
    by_cases v : k = j
    · subst j
      simp [Duo.both,store]
    by_cases w : k = x.1.1
    · simp [w]
      split_ifs <;> omega
    simp [Duo.both,store,w,v,Ne.symm w]
    split_ifs <;> omega

theorem picked (h : masks (Duo.area x) (Duo.both x.1.1 j) n) : check n x := by
  rw [check,picks h le_rfl]
  split
  · exact h
  next b =>
    refine (masks_ok ..).mpr fun i => ?_
    rw [(masks_ok ..).mp h i]
    have l : i.val ≠ j := by omega
    simp [Duo.both,store,l]

theorem shorter (h : Duo.check n x t) : check n x := by
  unfold Duo.check at h
  split at h
  · split at h
    · contradiction
    split at h
    next q => exact picked q
    contradiction
  contradiction

/-! Compare the lengths and individual axis heights of the streams after prefix processing, with no assumption on the number of repeated pushes. -/
section
variable {z : State F}

theorem step_count (a : z.1.1 ≤ t.1) :
    (action n x (advise n x) z).1.1 ≤ (Duo.pushTwo n x t).1 := by
  rw [Duo.pushTwo]
  split
  next h =>
    have l : 5 < t.1 := by
      by_contra e
      simp [Duo.check,e] at h
    rw [action,ite_eq_left (show (advise n x).1 = true from shorter h)]
    change z.1.1 ≤ t.1-6+1+1+1+1+1+1
    omega
  rw [action]
  split
  · exact a.trans (Nat.le_succ _)
  exact Nat.succ_le_succ a

theorem compared (n : ℕ) (x : Tableau F) (t : Replace.Packet F) :
    (clean n x t).2.1 ≤ (Duo.pass n t).1 := by
  let u := pack n t
  suffices ∀ k, k ≤ u.1 → (walk n u x.2 (marks n u) k).1.1 ≤ (Duo.tour n u k).1 from
    this _ le_rfl
  intro k l
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [walk,scan,Duo.tour,scan,marks,tab_in _ _ l]
    exact step_count (ih (Nat.le_of_succ_le l))

end

end NR53.Branched.Reduce.Peel
