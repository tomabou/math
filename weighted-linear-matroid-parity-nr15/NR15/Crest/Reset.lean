import NR15.Crest.Marked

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

theorem width_pos (q : Stored t.array.matrix t.charge (t.read x) x) :
    NeZero (Digit.width x) := by
  obtain ⟨n,τ,C,s,r,_⟩ := q.full.shared
  let i : Fin t.pairs := ⟨0,t.bounds.2.2.2.1⟩
  let j := (Branched.layout τ).leg (i,true)
  have f : Digit.width x = n := r.filed.length
  exact ⟨f ▸ (Nat.ne_zero_of_lt j.isLt)⟩

theorem small_owner (q : Stored t.array.matrix t.charge (t.read x) x)
    (i : ℕ) : Inspect.amount x i ≤ 2*t.rows := by
  unfold Inspect.amount
  dsimp only
  rw [Nested.Seats.hist,Nested.Seats.freq]
  exact (card_filter_le ..).trans ((card_range _).le.trans q.rows)

def answer (t : Stage F) (x : Digit.Frame F) (o : Root.Output) :=
  Root.applyAnswer t.pairs x.1.1.1 o
def pivot (t : Stage F) (x : Digit.Frame F) (o : Root.Output) :=
  Renew.turn t x (answer t x o)
def changed (t : Stage F) (o : Root.Output) := chosen t.pairs o.2.1
def update (t : Stage F) (x : Digit.Frame F) (o : Root.Output) (k : ℕ) :=
  Inspect.revise t (pivot t x o) (answer t x o).1 k

namespace Marked
variable (q : Marked t x) (v : Root.Correct t x g o)
include q v

theorem permitted : Renew.Allowed t x (answer t x o) :=
  ⟨q.stored,q.sums,v.actual.tie⟩

theorem observed (h : ∀ i ∈ changed t o, Inspect.amount (pivot t x o) i.val ≤ k) :
    Inspect.Allowed t (pivot t x o) (answer t x o).1 k (changed t o) := by
  have u := q.permitted v
  have b := u.stored
  refine ⟨.stay b (Prune.after u q.prepared) (Renew.fresh_sums
    (m:=Chart.renew (Renew.page t x (answer t x o)) x.2.2)),width_pos b,?_,h⟩
  change chosen _ _ = align (chosen _ _) (t.read x).marks (chosen t.pairs o.2.1)
  rw [q.marks,← v.spent]
  exact (Root.align_diff (t.read x).chosen (chosen t.pairs (answer t x o).1)).symm

end Marked


end NR15.Crest
