import Rank2.Reference.Plan
import Rank2.Priority.Delete
import Rank2.CheckRank.Rank

/-! A single test for a minor of the target order suffices for every
deletion. All tests refer to the original factor buffers. -/
set_option autoImplicit false
namespace Rank2.Reference
open Synth CheckRank Pencil

variable {n p m k : ℕ} {K : Type} [Field K] [DecidableEq K]
  {a : Data n p m K} {s : Support m}

theorem detects (h : rank a s ≤ k) :
    (hasMinor n p m k s).eval (theory (entriesOf a 0)) = true ↔ rank a s = k := by
  change (hasMinor n p m k s).holds (entriesOf a 0) ↔ _
  rw [holds_hasMinor,Synth.recover]
  constructor
  · rintro ⟨i,j,hq⟩
    exact le_antisymm h (minor_le_fracRank hq)
  · rintro rfl
    exact fracRank_minor _

attribute [local irreducible] Pencil.rank
def shrink (n p m k : ℕ) : List (Fin m) → Support m → Plan n p m
  | [], s => .output (Audit.encode n p (k,s))
  | i :: l, s =>
    let t := Support.drop s i
    .branch (hasMinor n p m k t) (shrink n p m k l t) (shrink n p m k l s)

theorem shrink_ok (l : List (Fin m)) (hs : rank a s = k) (hk : k ≤ min n p) :
    let r := (shrink n p m k l s).eval a
    r.1.val = k ∧ r.2 = l.foldl (Pencil.discard a k) s := by
  induction l generalizing s with
  | nil =>
    simp only [shrink,Plan.eval,Audit.encode,min_eq_left hk]
    simp
  | cons i l ih =>
    have hd : rank a (Support.drop s i) ≤ k :=
      (rank_mono a (Support.drop_le s i)).trans_eq hs
    rw [shrink,Plan.eval]
    dsimp only
    by_cases he : rank a (Support.drop s i) = k
    · rw [ite_eq_left ((detects hd).mpr he)]
      rw [List.foldl_cons,Pencil.discard,ite_eq_left he.ge]
      exact ih he
    · rw [ite_eq_right ((detects hd).not.mpr he)]
      rw [List.foldl_cons,Pencil.discard,ite_eq_right (lt_of_le_of_ne hd he).not_ge]
      exact ih hs

end Rank2.Reference
