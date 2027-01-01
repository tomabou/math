import FastLDMI.Audit.History.Page

/-!
# A single bound across consecutive binary places

The factor in the recurrence depends only on dimension. The contribution
from physical motion within digits is additive before the next digit.
-/

open Finset LDMI Sum
namespace FastLDMI.Audit.History
open Scaling Numeric Numeric.Dispatch Numeric.Entry Numeric.Entry.StorageOps Numeric.Entry.Code
  Global Tier.Install Tier.Service Tier.Tail

set_option synthInstance.maxSize 1500

variable {m i : ℕ} {K : Type} [Field K] [DecidableEq K]
    {p : Global.Bank m i K} {v : Vouchers} {k : Global.Prices}
    {b c : Fin i → ℤ} {P : Entry.Canopy (Fin m) (Fin i) K}
    {y : Dual.Result m i (Global.Slot m i K)}
    {h : 0 < m} {W t : ℕ}

open Signed CallTree
variable {A : Dual.Instance i K} {R N : ℕ}
    {x : ChartNode m i (Global.Slot m i K)}

def factor (n : ℕ) := 4*n+7

def limit (n W k r d : ℕ) := factor n ^ k * (r + feeCap n W + 1 + d)

theorem base_le (n : ℕ) : 1 ≤ factor n := by unfold factor; omega

theorem small (n W k r d : ℕ) :
    r + feeCap n W + 1 + d ≤ limit n W k r d :=
  Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (base_le n))

theorem once (n W r d : ℕ) :
    amount n W r + d + feeCap n W + 1 ≤ factor n * (r + feeCap n W + 1 + d) := by
  have z : amount n W r + d + feeCap n W + 1 +
      (5*r+4*n+4+(4*n+6)*d) = factor n * (r + feeCap n W + 1 + d) := by
    unfold factor amount restored roofBound branches budget
    ring
  exact Nat.le.intro z

theorem successor (n W k r d e s : ℕ) (u : s ≤ amount n W r + d) :
    limit n W k s e ≤ limit n W (k+1) r (d+e) := by
  unfold limit
  rw [pow_succ,mul_assoc]
  have b := once n W r (d+e)
  exact Nat.mul_le_mul_left _ (by omega)

noncomputable def displacement (l : List (Page p)) := (l.map drift).sum

/-- The incoming parameter of the next page is exactly the debt of
the store just returned. -/
inductive FollowsPages (W : ℕ) : ℕ → List (Page p) → Prop where
  | nil (r) : FollowsPages W r []
  | step {r j l} (current : Admitted W r j)
      (tail : FollowsPages W (debt (root j.last)) l) :
      FollowsPages W r (j::l)

theorem bounded {l : List (Page p)} {T : ℕ}
    (h : FollowsPages W R l)
    (large : limit p.n W l.length R (displacement l) ≤ T) :
    ∀ j ∈ l, Holds W T j := by
  induction h with
  | nil => simp
  | @step r j l a _ ih =>
    have next := successor p.n W l.length r (drift j) (displacement l)
      (debt (root j.last)) (forward a)
    have cur := successor p.n W l.length r (drift j) (displacement l)
      (amount p.n W r + drift j) le_rfl
    have point := small p.n W l.length (amount p.n W r + drift j) (displacement l)
    have all := small p.n W (l.length+1) r (drift j + displacement l)
    change limit p.n W (l.length+1) r (drift j + displacement l) ≤ T at large
    intro x b
    rcases List.mem_cons.mp b with rfl|u
    · exact during a (by omega) (by omega)
    exact ih (next.trans large) _ u

end FastLDMI.Audit.History
