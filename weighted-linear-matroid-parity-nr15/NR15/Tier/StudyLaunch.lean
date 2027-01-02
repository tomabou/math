import NR15.Tier.StudySpan
import NR15.Tier.StudyWalk

/-! Install the one-colour column, without changing a single
ordinary pair, interior, price or mark. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew NR53.Front Finset Classical
open NR53.Branched NR15.Digit NR53.Phase NR53.Wedge NR53.Skew.Hubs
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}

def install (z : Depot F) (c : Mem F) (B : ℕ) : Cabinet F :=
  (((((z.1.1.1.1,z.1.1.1.2.1,z.1.1.1.2.2.1,c),z.1.1.2),↑B,4*B,fun _ => 0),0,fun _ _ => 0),z.2)

def signal (t : Stage F) (x : Digit.Frame F) (a : Mem F) :=
  tested (request (params t x a))
def clock (t : Stage F) (x : Digit.Frame F) (a : Mem F) :=
  install (depot x) (signal t x a) (budgetAt t x)
def arrival (t : Stage F) (x : Digit.Frame F) (a : Mem F) :=
  conclude (clock t x a)

namespace Witness
variable (b : Witness t x) (a : Mem F)
abbrev target := b.R.inputRow (b.external a)

theorem begin (h : b.One a) : Stacked (b.target a) (clock t x a) b.P := by
  have u := b.c.stack
  have d := u.root.data
  refine ⟨⟨⟨d.length,d.bound,d.hub,d.mat,fun _ => rfl,d.color,b.painted a h⟩,
    u.root.pair,?_,u.root.same⟩,u.clean,u.saved⟩
  intro i _
  have r := abs_le.mp (b.peak i)
  change 0 ≤ (budgetAt t x:ℤ) + b.price i
  omega

theorem walk (h : b.One a) : Walk (b.target a) (clock t x a) b.P (arrival t x a) :=
  Front.walk (b.begin a h)

theorem history (h : b.One a) : History b.τ b.A b.s (arrival t x a)
    (realPairs t.pairs (∅ : Selection t.rows)) := by
  have p : History b.τ b.A b.s (clock t x a) (realPairs t.pairs (∅ : Selection t.rows)) :=
    ⟨b.q.filed.trace.physical,b.q.filed.trace.depth,b.q.filed.trace.paint,b.q.filed.trace.fee⟩
  exact p.advance (b.walk a h)

theorem horizon {y : Fin b.n → F} {i : ℤ} (q : quote (clock t x a).1.1 y i)
    (J : Selection t.pairs) :
    (∑ j ∈ J, due t x j) ≤ i + leftTime (clock t x a) := by
  obtain ⟨j,_,e⟩ := q.2
  change i = b.price j - budgetAt t x at e
  have p := abs_le.mp (b.peak j)
  have r := due_bound (t:=t) (x:=x) J
  change _ ≤ i + ↑(4*budgetAt t x:ℕ)
  omega

end Witness
end NR15.Tier.Study
