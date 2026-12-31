import Rank2.RightBasis.Book

/-! Invariant after all labels with number at least b have been visited.
A partial collection may have redundant labels before elimination. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.RightBasis
open Pencil
variable {n p m b : ℕ} {K : Type} [Field K] {a : Data n p m K} {u : Book m}

structure Loose (a : Data n p m K) (u : Book m) (b : ℕ) : Prop where
  order : StrictMono u.pick
  floor : ∀ j, b ≤ (u.pick j).val
  covers : ∀ i : Fin m, b ≤ i.val → col a i ∈ space (thin a u.pick) (suffix u.pick i)

theorem Loose.push {i : Fin m} (h : Loose a u (i.val+1)) : Loose a (u.put i) i.val := by
  have hp (j : Fin u.count) : i < u.pick j := h.floor j
  refine ⟨?_,?_,?_⟩
  · rw [Book.pick_put]
    exact Fin.strictMono_cons.mpr ⟨hp,h.order⟩
  · intro j
    change Fin (u.count+1) at j
    cases j using Fin.cases with
    | zero => rw [Book.pick_new]
    | succ j => rw [Book.pick_old]; exact (hp j).le
  · intro k hk
    rcases hk.eq_or_lt with he|hl
    · obtain rfl := Fin.ext he
      have hm := col_mem (a := thin a (u.put i).pick) (s := suffix (u.put i).pick i)
        (i := (0 : Fin (u.count+1))) (by simp [suffix])
      change col a ((u.put i).pick (0 : Fin (u.count+1))) ∈ _ at hm
      rw [Book.pick_new] at hm
      exact hm
    · refine (show space (thin a u.pick) (suffix u.pick k) ≤ _ from space_le ?_)
        (h.covers k hl)
      intro j hj
      have hm := col_mem (a := thin a (u.put i).pick) (s := suffix (u.put i).pick k) (i := j.succ)
        (by simpa [suffix] using hj)
      change col a ((u.put i).pick j.succ) ∈ _ at hm
      rw [Book.pick_old] at hm
      exact hm

structure Ready (a : Data n p m K) (u : Book m) (b : ℕ) : Prop extends Loose a u b where
  rank : (flat a u).rank = u.count

namespace Ready

theorem empty (a : Data n p m K) : Ready a (Book.empty m) m := by
  refine ⟨⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i hi => (i.isLt.not_ge hi).elim⟩,?_⟩
  exact Nat.eq_zero_of_le_zero ((Matrix.rank_le_card_height _).trans (Fintype.card_fin _).le)

theorem size (h : Ready a u b) : u.count ≤ n*p :=
  h.rank.ge.trans ((Matrix.rank_le_card_width _).trans (Fintype.card_fin _).le)

theorem spans (h : Ready a u 0) : Spans a u.pick := fun i => h.covers i (Nat.zero_le _)

end Ready
end Rank2.RightBasis
