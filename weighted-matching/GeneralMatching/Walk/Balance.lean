import GeneralMatching.Walk.Account

/-! 三つの状態遷移の償却。価格変更だけでは反復を進めない。 -/
namespace GM.Walk
open Finset WM Search Owner Alarm Visit
noncomputable section
variable {F H : Tree} {G : Network} {K L : Cycles} {s s' : Paint} {τ δ : ℝ}
  {y a g y' a' g' : ℕ → ℝ} {i j k z v u w n e d m : ℕ} {S T U : Nodes}
  {l r : List ℕ} {p : Ports}

namespace Shrinks
variable (b : Shrinks F s H s') (sc : Spread F s H s' S)
include b sc

theorem grow (eq : H.R = F.R) (hi : i ∈ F.R) (o : Far s i) (a : Outer s' i) :
    Pays F s H s' S 2 := by
  have drop : i ∈ hidden F s \ hidden H s' := by
    refine mem_sdiff.mpr ⟨mem_hidden.mpr ⟨F.roots hi,?_⟩,?_⟩
    · rw [seen,Tree.own hi]; exact fun c => c.ne_far o rfl
    intro h
    have e := Tree.own (show i ∈ H.R from eq.symm ▸ hi)
    have := (mem_hidden.mp h).2
    rw [seen,e] at this; exact this a
  have le := b.drop (new_sub sc)
  have one := b.drop (singleton_subset_iff.mpr drop)
  rw [card_singleton] at one
  unfold Pays structural; rw [eq]; omega

theorem merge (roots : H.R.card + k = F.R.card + 1) (large : 3 ≤ k) :
    Pays F s H s' S (k+1) := by
  have := b.drop (new_sub sc)
  unfold Pays structural; omega

theorem openAt (hz : z ∈ F.R) (inner : Inner s z) (gone : z ∉ H.I)
    (roots : H.R.card+1 = F.R.card+(F.C z).card) :
    Pays F s H s' S ((F.C z).card+2) := by
  have drop : z ∈ hidden F s \ hidden H s' := by
    refine mem_sdiff.mpr ⟨mem_hidden.mpr ⟨F.roots hz,?_⟩,fun h => gone (hidden_sub _ _ h)⟩
    rw [seen,Tree.own hz]; exact not_outer inner
  have le := single_le_sum (f:=fun i => (F.C i).card+1) (fun _ _ => Nat.zero_le _) drop
  have := b.drop (new_sub sc)
  dsimp only at le
  have := b.exact
  unfold Pays structural; omega

end Shrinks

theorem root_merge (c : Crown F G y T z p) :
    c.fold.grow.R.card + T.card = F.R.card + 1 := by
  change (insert z (F.R \ T)).card + T.card = _
  rw [card_insert_of_notMem (fun h => c.new (mem_sdiff.mp h).1)]
  have := card_sdiff_add_card_eq_card c.sub; omega

theorem root_open (o : Unfold F y z) :
    o.tree.R.card + 1 = F.R.card + (F.C z).card := by
  rw [o.roots,card_union_of_disjoint (o.dis.mono_left (erase_subset ..))]
  have := card_erase_add_one o.root; omega

end
end GM.Walk

