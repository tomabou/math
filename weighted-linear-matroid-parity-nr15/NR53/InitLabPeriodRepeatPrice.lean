import NR53.InitLabPeriodStrideRearmed
import NR53.InitLabPeriodTurnFinal
import NR53.FixedLogic

/-! Reuse the saved observation window when the next instruction is another search. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Front Phys Ordinary UpperFile Wedge Spin Spin.Deferred Recovery.Extract Substitute.Pool
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {Q : I → ℕ} {N u rank H d r m n : ℕ} {δ : ℝ}
namespace Bound
open Restitch
variable {k K N₀ j₀ : ℕ} {e : Stock.Engine F k δ} {X : Type}
namespace Turn
variable {a : Turn F} {x : I → Turn F}
  {M j H₀ N₁ R₀ : I → ℕ}

/-! Keep the last search input beside its answer and use only the three ticket bits and live count in the decision. -/
section
variable {w z i : ℕ}

abbrev Mail (F : Type) := (Wave.Output F × Addresses) ×
  ((Refill.File F × Refill.Fast.Ranges) × Addr × Mem F) × Mem Bool × Mem ℕ
abbrev Parcel (F : Type) := Exchange F × Ledger.Log F × Addresses × Answer × ℕ × Mail F
abbrev Proposal (F : Type) :=
  (((Stock.Ticket × Bool × Parcel F) × Header F) × ℕ × Bool) × Header F

def keep (y : (Stock.Ticket × Bool) × ℕ × Bool) :=
  y.2.2 && !y.1.1.2.1 &&
    (if y.1.1.1 then decide (0 < y.2.1) && (y.1.2 || y.1.1.2.2) else y.1.2)

theorem fixed_keep : Fixed F keep := by
  have f := Fixed.var (F:=F) (X:=(Stock.Ticket × Bool) × ℕ × Bool)
  have v := ((Fixed.num 0).lt f.snd.fst).both (f.fst.snd.either f.fst.fst.snd.snd)
  exact (f.snd.snd.both f.fst.fst.snd.fst.neg).both (f.fst.fst.fst.branch v f.fst.snd)

def classify (p : Proposal F) :=
  let t := p.1.1.1
  keep ((t.1,t.2.1),t.2.2.2.2.2.2.1,p.1.2.2)

theorem fixed_classify : Fixed F (classify (F:=F)) := by
  have p := Fixed.var (F:=F) (X:=Proposal F)
  have t := p.fst.fst.fst
  exact ((t.fst.pair t.snd.fst).pair
    (t.snd.snd.snd.snd.snd.snd.fst.pair p.fst.snd.snd)).seq fixed_keep

/-! A continuation carries a valid next search header. Every last instruction exposes its reversal file. -/

theorem charge_idle (h : a.drop e = false) : (a.charges e).2.1 = false := by
  cases z : (a.charges e).2.1
  · rfl
  unfold charges Stock.Engine.flags at z
  have r := Stock.observe_iff.mp z
  exact Bool.noConfusion (h.symm.trans ((drop_iff a e).mpr r.1))

/-! The same search fee covers the width scan as well as a conservative instruction count. -/

def cap (a : Turn F) := a.settings.1.1 + a.scale^2

theorem cost_capacity (a : Turn F) (k : ℕ) (h : 0 < δ) (M j : ℕ) (v : 0 < a.scale) :
    (↑(3*a.scale^14*M:ℕ):ℝ) ≤ a.cost k δ M j := by
  let r := a.request
  have u : 0 < r.2.1 := v
  have c : (3 * a.scale^14 : ℕ) ≤ Stock.searchUnits k j r :=
    (Nat.mul_le_mul_left 3 (Stock.short_cost (k:=k) u)).trans (Nat.le_add_right _ _)
  have d : (M:ℝ) ≤ NR53.Interval.rate δ r.2.1 M :=
    Ordinary.Route.multiplier_ge (pow_pos u _) h.le M
  rw [Nat.cast_mul]
  apply (mul_le_mul (Nat.cast_le.mpr c) d (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans
  exact le_mul_of_one_le_right
    (mul_nonneg (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans d))
    (Nat.one_le_cast.mpr (logFactor_pos M))

/-! Every successful instruction decreases the number of unresolved singletons or uses a positive amount of remaining time. -/
def unsettled (a : Turn F) :=
  (chosen a.settings.1.1 a.params.2.2.1.2).card

def potential (a : Turn F) := a.unsettled + (a.scale^2 - a.kit.tick)

theorem potential_le (a : Turn F) : a.potential ≤ a.cap := by
  have r : a.unsettled ≤ a.settings.1.1 := by
    unfold unsettled
    exact (Finset.card_le_univ _).trans (le_of_eq (Fintype.card_fin _))
  exact Nat.add_le_add r (Nat.sub_le _ _)

theorem potential_drop (h : a.drop e = true) : (a.rearmed e).potential < a.potential := by
  exact Nat.add_lt_add_right ((drop_iff a e).mp h) _

end

end Turn
end Bound

end NR53.Branched.Rescan.Period
