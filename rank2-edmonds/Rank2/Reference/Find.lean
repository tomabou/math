import Rank2.Reference.Greedy

/-! Try the possible ranks from the greatest to the least. A failure at
k proves the new upper bound k-1 by the nonzero-minor characterization. -/
set_option autoImplicit false
namespace Rank2.Reference
open Synth CheckRank Pencil
variable {n p m k : ℕ} {K : Type} [Field K] [DecidableEq K]
  {a : Data n p m K} {full : Bool}

omit [DecidableEq K] in
theorem cap (a : Data n p m K) : rank a (Support.all m) ≤ min n p := by
  rw [Pencil.rank,fracRank]
  exact le_min ((Matrix.rank_le_card_height _).trans (by simp))
    ((Matrix.rank_le_card_width _).trans (by simp))

attribute [local irreducible] Pencil.rank

def report (n p m k : ℕ) (full : Bool) : Plan n p m :=
  if full then shrink n p m k (List.finRange m) (Support.all m)
  else .output (Audit.encode n p (k,fun _ => false))

def Goal (a : Data n p m K) (full : Bool) (r : Audit.Report n p m) : Prop :=
  r.1.val = rank a (Support.all m) ∧ (full = true → Pencil.First a r.2)

theorem report_ok (hk : rank a (Support.all m) = k) :
    Goal a full ((report n p m k full).eval a) := by
  have hl : k ≤ min n p := hk ▸ cap a
  cases full
  · simp [Goal,report,Plan.eval,Audit.encode,min_eq_left hl,hk]
  obtain ⟨hr,ht⟩ := shrink_ok (List.finRange m) hk hl
  refine ⟨hr.trans hk.symm,fun _ => ?_⟩
  rw [report,ite_eq_left rfl,ht]
  simpa only [hk] using first_fold a

def scan (n p m : ℕ) (full : Bool) : ℕ → Plan n p m
  | 0 => .output (0,fun _ => false)
  | k+1 => .branch (hasMinor n p m (k+1) (Support.all m))
      (report n p m (k+1) full) (scan n p m full k)

theorem scan_ok (h : rank a (Support.all m) ≤ k) :
    Goal a full ((scan n p m full k).eval a) := by
  induction k with
  | zero =>
    have ht : rank a (fun _ => false) ≤ rank a (Support.all m) :=
      rank_mono a (Support.le_all _)
    exact ⟨Nat.eq_zero_of_le_zero h |>.symm,fun _ =>
      ⟨le_antisymm ht (h.trans (Nat.zero_le _)),fun _ hi => by cases (show false = true from hi)⟩⟩
  | succ k ih =>
    rw [scan,Plan.eval]
    by_cases he : rank a (Support.all m) = k+1
    · rw [ite_eq_left ((detects h).mpr he)]
      exact report_ok he
    · rw [ite_eq_right ((detects h).not.mpr he)]
      exact ih (by omega)

def prepare (n p m : ℕ) (full : Bool) : Plan n p m := scan n p m full (min n p)

theorem correct (a : Data n p m K) (full : Bool) :
    Goal a full ((prepare n p m full).eval a) :=
  scan_ok (cap a)

end Rank2.Reference
