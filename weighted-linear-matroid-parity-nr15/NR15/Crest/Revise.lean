import NR15.Crest.Reset

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Crest

open NR53 NR15.Digit NR15.Flag NR15.Summit NR15.Control NR15.Tier.Study Finset
open NR53.Branched NR53.Substitute.Pool
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x y : Digit.Frame F}
  {g k j h n : ℕ} {σ δ : ℝ} {ι : Type} {T : ι → Stage F} {X : ι → Digit.Frame F}
  {o : Root.Output} {u : Ordinary.Answer}

namespace Marked
variable (q : Marked t x) (v : Root.Correct t x g o)
include q v

theorem success (h : ∀ i ∈ changed t o, Inspect.amount (pivot t x o) i.val ≤ k) :
    Marked t (update t x o k) := by
  have w := q.permitted v
  have s := q.observed v h
  have p := s.repriced (n:=span t) (by unfold span;omega) (Prune.after w q.prepared)
  exact ⟨p,rfl,(q.truth v).toCut.noNeutral q.feasible⟩

theorem budget_ok (h : 2*t.rows ≤ k) : Marked t (update t x o k) :=
  q.success v (fun _ _ => (small_owner (q.permitted v).stored _).trans h)

theorem pivoted : Station.State t (pivot t x o) (span t) := by
  have w := q.permitted v
  have e := radius_bound t
  exact ⟨w.stored,Renew.fresh_sums (m:=Chart.renew (Renew.page t x (answer t x o)) x.2.2),
    w.small e.1 e.2.2,Prune.after w q.prepared⟩

theorem high (h : 2*t.rows ≤ k) :
    Marked t (update t x o k) ∧ (t.read (update t x o k)).dual = (t.read x).dual ∧
    Root.Capped t.array.matrix (markedCost t.charge (t.read x).chosen)
      (t.read x).dual (t.read x).chosen (t.read x).live
      (t.read (update t x o k)).chosen (t.read (update t x o k)).live g o.1 :=
  ⟨q.budget_ok v h,rfl,q.truth v⟩
end Marked

theorem flipped (v : Root.Correct t x g o) (k : ℕ) :
    (t.read x).chosen ∆ (t.read (update t x o k)).chosen = changed t o :=
  v.spent


end NR15.Crest
