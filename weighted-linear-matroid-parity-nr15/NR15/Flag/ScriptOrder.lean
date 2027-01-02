import NR15.Flag.ScriptBounds

/-! Stable order and genuine births imply the two time-interval
conditions of the dyadic replay. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Script
open NR53 NR15.Run NR15.Root.Flag Numerical Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w r : ℕ}
    {δ : ℝ} {ι : Type*} {T : ι → ℝ}
    {G H : Mem F}
variable {X : Trial F} {A : Track F} {v : Static.Answers F}

namespace Preserves

variable (u : Preserves X.1)
include u

def place (u : Preserves A) (t i : ℕ) :=
  if h : t < A.1 ∧ Script.marked (A.2 t) i then Classical.choose (((u.marked t h.1).shown i).mp h.2)
    else 0

theorem located (b : Static.live (book X) i t) :
    pinned (X.1.2 t) i (u.place t i) := by
  obtain ⟨h,y⟩ := alive.mp b
  rw [place,dite_eq_left ⟨h,y⟩]
  exact Classical.choose_spec (((u.marked t h).shown i).mp y)

def census (u : Preserves X.1) (p : Set.InjOn X.2.1.2 (range X.2.1.1)) :
    Static.Census (book X) where
  single t h := by
    change t < X.1.1 at h
    rw [enumerated h]
    exact (u.marked _ h).unique
  pro := p
  rank := u.place
  locate t i h := by
    rw [enumerated (alive.mp h).1]
    exact u.located h
  priority t i j a b c d h := by
    have y := (alive.mp c).1
    exact (u.marked _ y).follows (u.located c) (u.located d)
      (u.rank t y i j (alive.mp c).2 (alive.mp d).2 ⟨_,_,u.located a,u.located b,h⟩)

theorem period (i : ℕ) : Dyad.Period (Static.live (book X) i) := by
  intro a b c l r y
  induction c, r using Nat.le_induction with
  | base => exact id
  | succ c d ih =>
    intro h
    apply ih
    obtain ⟨p,q⟩ := alive.mp h
    apply alive.mpr
    refine ⟨Nat.lt_of_succ_lt p,?_⟩
    by_contra t
    have m : Fresh X.1 (c+1) i := ⟨q,fun _ => t⟩
    exact u.fresh _ p i m a (by omega) (alive.mp y).2

end Preserves
end NR15.Flag.Script
