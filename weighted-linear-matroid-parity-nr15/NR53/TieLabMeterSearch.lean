import NR53.TieLabMeterCounts

/-! Allocate one digit of middle-band work. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period.Stock.Meter
open Finset Snapshot Phase Packing Substitute.Pool Ordinary
open NR53.Interval NR53.Interval.Restarting
open Recovery.Extract NR53.Rack
variable {F : Type} [Field F] [DecidableEq F]
  {k u N r p h j : ℕ} {δ : ℝ} {z : Request F}
  {A : Mat F r p} {c : Fin p → ℤ} {X Y Z : Snapshot r p h}
  {b f : NR53.Counts} {x y : List (Request F)} {K : Selection p}
variable {t i j₀ L z₀ : ℕ} {d : Bool} {sig : Ticket}
  {l : Answer} {a : Settings} {I₀ I₁ : Selection r} {J E Z₀ : Selection p}
  {D : Prices r h}
open scoped Classical
open NR53.Branched.Rounds (bits bits_le bits_lt)
variable {T U : Selection r} {R : Selection p} {n i₀ : ℕ}

section
variable {P₀ R₀ C C' : ℝ} {s l₀ w₀ s' l₁ w₁ : ℕ}

def allocation (δ : ℝ) (u N r : ℕ) (P₀ R₀ : ℝ) :=
  invoice δ u N r P₀ R₀ (15099*u^6*logFactor r) (30097*u^5*logFactor r)
    (15000*u^4*logFactor r) (u^8)

theorem Totals.allocation_le (t : Totals δ u N P₀ R₀ X Y b j s l₀ w₀ C)
    (uk : 0 < u) (sz : r ≤ u^12)
    (a : b.area + coins b ≤ 15000*r*logFactor r) (m : b.special ≤ 96*logFactor r)
    (ex : j ≤ 97*logFactor r) (small : X.live.card ≤ u^8)
    (pd : 0 ≤ P₀) (rd : 0 ≤ R₀) :
    C ≤ allocation δ u N r P₀ R₀ :=
  t.cost.trans (invoice_mono pd rd (t.progress.frequency uk sz (by omega) m)
    (t.windows.count uk sz a ex) (repair_count t.repairs uk sz a)
    ((Nat.sub_le _ _).trans small))

/-! Apply W.6 to the complete numerical prefix including the upper band. -/
theorem Tally.allocated {W : Snapshot r p h}
    (t : Tally A c δ u N P₀ R₀ X Y b j C)
    (uk : 0 < u) (sz : r ≤ u^12)
    (full : Completed A K ∅) (init : Prefix A c W X f)
    (gap : 4*NR53.cost c K ≤ W.amount c + 12*r)
    (unmarked : W.marks = ∅) (small : W.vertices ≤ 2*r)
    (ex : j ≤ b.special + 1) (mid : X.live.card ≤ u^8)
    (pd : 0 ≤ P₀) (rd : 0 ≤ R₀) :
    C ≤ allocation δ u N r P₀ R₀ := by
  obtain ⟨_,_,_,q⟩ := t.price
  obtain ⟨a,m,_⟩ := (concat init t.history).w6 full gap unmarked small
  have := logFactor_pos r
  simp only [NR53.Counts.append] at a m
  exact q.allocation_le uk sz (by unfold coins; omega) (by omega) (by omega) mid pd rd

end

/-! The middle-band search debit is bounded by a fixed multiple of the digit price. -/
theorem search_bound (uk : 0 < u) (r : ℕ) :
    debit u r (15099*u^6*logFactor r + 3*(30097*u^5*logFactor r)) (u^8)
      (15000*u^4*logFactor r) ≤ 963513*whole u*logFactor r^2 := by
  have a : 1 ≤ logFactor r := logFactor_pos r
  have b := Nat.pow_le_pow_right uk (by decide : 5 ≤ 6)
  have c : logFactor r ≤ logFactor r^2 := Nat.le_self_pow (by decide) _
  have d : u^4 ≤ u^5 := Nat.pow_le_pow_right uk (by decide)
  have f := factor_le r
  unfold debit deposit
  calc
    _ ≤ 3*u^14*(3*logFactor r*(15099*u^6*logFactor r+3*(30097*u^6*logFactor r)))
      + 3*u^8*u^12*logFactor r^2 + 15000*u^5*logFactor r^2*u^15 := by
        apply Nat.add_le_add (Nat.add_le_add _ _) _
        · gcongr
        · exact Nat.le_mul_of_pos_right _ (pow_pos a _)
        · gcongr
    _ = _ := by unfold whole; ring

end NR53.Branched.Rescan.Period.Stock.Meter
