import FastLDMI.Accounting.Trace

/-!
  Integer upper-band budget (D31), including the periods at different
  prices.  Fast multiplication, warm-start construction and the numeric
  price forest are not formalized here.
-/
namespace LDMI.Check

/-- For one price period, the cost in surviving terminals. -/
def rent : List Report → Nat
 | [] => 0
 | _ :: ts => tally Report.gains ts + rent ts

theorem exposure_rent (j : Nat) (ts : List Report) :
    exposure j ts = j * tally Report.gains ts + rent ts := by
  induction ts generalizing j with
  | nil => simp [exposure,rent]
  | cons t ts ih => simp only [exposure,tally_cons,ih,rent]; grind

/-- Unit price moves.  'left' is the number of surviving terminal axes.
The horizon may end with axes remaining. -/
inductive Survive : Nat → List Report → Nat → Prop
  | nil (left) : Survive left [] 0
  | last (t : Report) (left) (fit : 2*t.gains ≤ left) :
      Survive left [t] 0
  | step (t : Report) (left cost) {ts}
      (more : Survive left ts cost) :
      Survive (2*t.gains+left) (t::ts) (left+cost)

theorem Survive.totals {left cost : Nat} {ts} (h : Survive left ts cost) :
    2*tally Report.gains ts ≤ left ∧ 2*rent ts ≤ cost := by
  induction h with
  | nil => simp [rent]
  | last t l fit => simp [rent,fit]
  | step t l c _ ih => simp only [tally_cons,rent]; omega

theorem Survive.weighted {left cost : Nat} {ts} (h : Survive left ts cost) :
    2*exposure 1 ts ≤ left + cost := by
  have := h.totals
  rw [exposure_rent,Nat.one_mul]
  omega


/-- 'levels' can be any upper bound for the number of dyadic buckets.
'cost' is the charge of unit movements. -/
structure Period {σ ρ : Type} (D : Data σ ρ) where
  xs : List Report
  levels : Nat
  height : xs.length + 1 ≤ 2^levels
  traces : ∀ t ∈ xs, ∃ S, Trace D S start t
  initial : Nat
  cost : Nat
  moves : Survive initial xs cost

namespace Period
variable {σ ρ : Type} {D : Data σ ρ}

def account (p : Period D) :=
  p.xs.length * D.M + p.levels * D.M^2 + p.initial + p.cost +
    tally Report.flips p.xs

/-- Normalized version of the search, movement, correction and flip terms
in D31. The fixed initialization costs are handled once in 'upper_band'. -/
def work (n : Nat) (p : Period D) :=
    n^2*(2*tally Report.units p.xs + p.xs.length + tally Report.calls p.xs) +
      n*D.M*(2*tally Report.flips p.xs)

theorem ok (p : Period D) : Good D.M p.xs := by
  intro t ht
  obtain ⟨_,h⟩ := p.traces t ht
  exact h.schedule

theorem count (p : Period D) :
    D.M*tally Report.units p.xs ≤ 8*p.account := by
  have e := p.moves.weighted
  have l := all_prices p.levels p.ok p.height
  unfold account
  omega


theorem one (p : Period D) {n : Nat} (size : n ≤ D.M^2) :
    p.work n ≤ 27*n*D.M*p.account := by
  have hc := p.count
  have ht := Nat.mul_le_mul_left D.M (tally_calls p.ok)
  have length : D.M*p.xs.length ≤ p.account := by
    rw [Nat.mul_comm]
    unfold account
    omega
  have flips : tally Report.flips p.xs ≤ p.account := by unfold account; omega
  have hb : D.M*(2*tally Report.units p.xs + p.xs.length + tally Report.calls p.xs)
        + 2*tally Report.flips p.xs ≤ 27*p.account := by
    rw [Nat.mul_add,Nat.mul_add,show D.M*(2*tally Report.units p.xs) =
       2*(D.M*tally Report.units p.xs) by grind]
    omega
  have h := Nat.mul_le_mul_left (n*D.M) hb
  have lo := Nat.mul_le_mul_left
    (n*(2*tally Report.units p.xs + p.xs.length+tally Report.calls p.xs)) size
  unfold work
  grind

theorem whole (ps : List (Period D)) {n : Nat} (size : n ≤ D.M^2) :
    (ps.map (work n)).sum ≤ 27*n*D.M*(ps.map account).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (p.one size) ih


/-- If the movement, observation and dyadic accounts together cost A*n,
the normalized upper-band total is at most (27*A+2)*n^2*M. -/
theorem upper_band (ps : List (Period D)) {n A : Nat} (size : n ≤ D.M^2)
    (global : (ps.map account).sum ≤ A*n) :
    (ps.map (work n)).sum + n^2 + n*D.M*n ≤ (27*A+2)*n^2*D.M := by
  have h := whole ps size
  have hh := Nat.mul_le_mul_left (27*n*D.M) global
  have hm := Nat.mul_le_mul_left (n^2) D.large
  grind

end Period
end LDMI.Check

