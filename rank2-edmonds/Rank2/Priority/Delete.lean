import Rank2.Priority.Order

/-! Specification of deletion in increasing order. The fold is a proof
invariant. Each real test is paid for by the solver executing that fold. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Pencil
variable {n p m r : ℕ} {K : Type} [Field K] {a : Data n p m K} {s : Support m}
attribute [local irreducible] rank

def discard (a : Data n p m K) (r : ℕ) (s : Support m) (i : Fin m) : Support m :=
  if r ≤ rank a (Support.drop s i) then Support.drop s i else s

theorem discard_step (i : Fin m) (h : rank a s = r) :
    let u := discard a r s i
    u ≤ s ∧ rank a u = r ∧ (u i = true → rank a (Support.drop s i) < r) ∧
    ∀ j, i < j → u j = s j := by
  unfold discard
  split
  next he =>
    exact ⟨Support.drop_le _ _,le_antisymm ((rank_mono a (Support.drop_le _ _)).trans_eq h) he,
      fun hi => by simp at hi,fun j hj => by simp [Support.drop,hj.ne']⟩
  next he => exact ⟨le_rfl,h,fun _ => lt_of_not_ge he,fun _ _ => rfl⟩

theorem discarded {l : List (Fin m)} (h : rank a s = r)
    (hl : l.Pairwise (· < ·)) (hp : ∀ i ∈ l, ∀ j, i ≤ j → s j = true) :
    let y := l.foldl (discard a r) s
    y ≤ s ∧ rank a y = r ∧ ∀ i ∈ l, y i = true → rank a (Support.front y i) < r := by
  induction l generalizing s with
  | nil => exact ⟨le_rfl,h,by simp⟩
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.pairwise_cons.mp hl
    obtain ⟨hle,hr,hfail,hkeep⟩ := discard_step i h
    have hrest : ∀ k ∈ l, ∀ j, k ≤ j → discard a r s i j = true := by
      intro k hk j hj
      rw [hkeep _ ((hi _ hk).trans_le hj),hp k (List.mem_cons_of_mem _ hk) j hj]
    obtain ⟨hsub,he,hforce⟩ := ih hr hl hrest
    let y := l.foldl (discard a r) (discard a r s i)
    refine ⟨hsub.trans hle,he,fun k hk hon => ?_⟩
    rcases List.mem_cons.mp hk with rfl|hk
    · have hlower : Support.front y k ≤ Support.drop s k := by
        intro j
        rcases lt_trichotomy j k with hj|rfl|hj
        · simpa [Support.front,Support.drop,hj,hj.ne] using (show y ≤ s from hsub.trans hle) j
        · simp [Support.front]
        · simp [Support.drop,hj.ne',hp k (by simp) j hj.le]
      exact lt_of_le_of_lt (rank_mono _ hlower) (hfail (Support.of_true hsub hon))
    · exact hforce k hk hon

theorem first_fold (a : Data n p m K) :
    First a ((List.finRange m).foldl (discard a (rank a (Support.all m))) (Support.all m)) := by
  have ht := discarded (a := a) (s := Support.all m) rfl (List.pairwise_lt_finRange m)
    (fun _ _ _ _ => rfl)
  exact ⟨ht.2.1,fun i => ht.2.2 i (List.mem_finRange _)⟩

end Rank2.Pencil
