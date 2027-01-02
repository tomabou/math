import NR15.Flag.ScriptOrder

/-! All budgets in a track are aggregate. The same constants
apply after cutting out any contiguous subprogram. -/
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

def mass (A : Track F) := ∑ t ∈ range A.1, switches (A.2 t)
def work (A : Track F) := ∑ t ∈ range A.1, Query.charge (cmds (A.2 t))

structure Compact (A : Track F) (r : ℕ) : Prop extends Preserves A where
  keys : ∃ S : Finset ℕ, S.card ≤ r ∧ ∀ t < A.1, ∀ i, Script.marked (A.2 t) i → i ∈ S
  changes : mass A ≤ r
  actions : work A ≤ r

namespace Compact
variable (u : Compact X.1 r)

include u in
theorem depth : X.1.1 ≤ r := by
  have k : (X.1.1:ℝ) ≤ work X.1 := by
    unfold work
    simpa using (sum_le_sum (s:=range X.1.1) (fun i _ => Query.floor (cmds (X.1.2 i))))
  exact Nat.cast_le.mp (k.trans u.actions)

include u in
theorem short (h : t < X.1.1) : (list (X.1.2 t)).1 ≤ r := by
  obtain ⟨S,q,b⟩ := u.keys
  rw [← card_range (list (X.1.2 t)).1]
  refine (card_le_card_of_injOn (list (X.1.2 t)).2 ?_ (u.marked t h).unique).trans q
  intro i e
  exact b _ h _ ((u.marked t h).active ⟨mem_range.mp e,rfl⟩)

def permit (u : Compact X.1 r) (p : Set.InjOn X.2.1.2 (range X.2.1.1)) :
    Static.Permit (book X) r where
  census := u.toPreserves.census p
  period := u.toPreserves.period
  few := by
    obtain ⟨S,q,b⟩ := u.keys
    exact ⟨S,q,fun i t h => b _ (alive.mp h).1 _ (alive.mp h).2⟩
  rows t h := by
    change t < X.1.1 at h
    rw [enumerated h]
    exact u.short h

end Compact

theorem count (h : t < X.1.1) : Static.mass (book X) t = switches (X.1.2 t) := by
  unfold Static.mass switches Static.original
  rw [enumerated h]
  have g : Static.choice (book X) t = entry (X.1.2 t) := funext fun i => assigned h
  rw [g]
  rfl

theorem weight (X : Trial F) : Static.weight (book X) = mass X.1 :=
  sum_congr rfl fun _ u => count (mem_range.mp u)

end NR15.Flag.Script
