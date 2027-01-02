import NR15.Last.Lift

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Last

open NR53 NR53.Skew NR15.Root.Index NR15.Root.DNS Finset
variable {F : Type} [Field F] [DecidableEq F]
  {n m k u w t l d R G : ℕ} {X Y A : Grid F} {s z : Stack} {y : Answer}
  {P Q S T : Finset ℕ} {J : Type} [Fintype J] {j : J → ℕ} {c : J → F}

open NR53.Elim

theorem all_relation (hw : w ≤ t) (hj : ∀ a, j a < w)
    (g : OnLive n w X (eliminate n w t X).1 j c) :
    Elim.Relation n X j c := by
  apply (padded_rel (fun k => (hj k).trans_le hw)).mpr
  apply live_relation (l:=2^Elim.depth n) (hw.trans (Nat.le_add_right _ n)) hj
  · exact fun h => (lt_irrefl _ h).elim
  · intro i hi ha
    by_cases p : i < n
    · simpa only [rectangle_in _ p ((hj _).trans_le hw)] using g i p ha
    · simp [rectangle,tab,p]

theorem earlier (f : ℕ → Bool) {i j : ℕ} (p : i < j) (q : j < (NR53.enumerate f n).1) :
    (NR53.enumerate f n).2 i < (NR53.enumerate f n).2 j := by
  induction n with
  | zero => simp [NR53.enumerate,scan] at q
  | succ n ih =>
    let a := NR53.enumerate f n
    have hh : NR53.enumerate f (n+1) = if f n then pushId n a else a := rfl
    rw [hh] at q ⊢
    split
    next h =>
      rw [ite_eq_left h] at q
      change j < a.1+1 at q
      have qi : i < a.1 := by omega
      simp only [pushId,store_other _ _ qi.ne]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ q) with e|e
      · rw [e,store_same]
        exact ((enumerate_spec f n).valid _ qi).1
      · rw [store_other _ _ e.ne]
        exact ih e
    next h =>
      rw [ite_eq_right h] at q
      exact ih q

def awake (n w : ℕ) (p : Mem ℕ) := NR53.enumerate (fun i => decide (p i < w)) n

variable {p : Mem ℕ}
theorem picked {i : ℕ} (h : i < (awake n w p).1) :
    (awake n w p).2 i < n ∧ p ((awake n w p).2 i) < w := by
  obtain ⟨v,e⟩ := (enumerate_spec (fun i => decide (p i < w)) n).valid _ h
  exact ⟨v,of_decide_eq_true e⟩

theorem located {i : ℕ} (hi : i < n) (h : p i < w) :
    ∃ a < (awake n w p).1, (awake n w p).2 a = i :=
  (enumerate_spec (fun i => decide (p i < w)) n).all i hi (decide_eq_true h)

/-- With no pivot the empty prefix suffices. In general take the row
cut immediately following the last requested active row. -/
theorem cut_exists (h : k ≤ (awake n w p).1) :
    ∃ l ≤ n, (∀ i < k, (awake n w p).2 i < l) ∧
      ∀ i < l, p i < w → ∃ a < k, (awake n w p).2 a = i := by
  cases k with
  | zero => exact ⟨0,Nat.zero_le _,by simp,by simp⟩
  | succ k =>
    have hk : k < (awake n w p).1 := h
    have hp := (picked hk).1
    refine ⟨_,hp,?_,?_⟩
    · intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|e
      · exact e.symm ▸ (Nat.lt_succ_self _)
      · exact Nat.lt_succ_of_lt (earlier _ e hk)
    · intro i hi v
      obtain ⟨a,t,rfl⟩ := located (lt_of_lt_of_le hi hp) v
      refine ⟨a,?_,rfl⟩
      by_contra! ho
      exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ hi)) (earlier _ ho t)


end NR15.Last
