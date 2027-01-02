import NR53.TieLabSavePay
import NR53.RivalPeriod

/-! Even at the largest allowed initial population, the clipped terms cost only the target exponent. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
open Ordinary Recovery.Extract Renew
open Phys.Uncut
variable {B : Board F} {d : Reader F}
open Period.Stock
variable {r n m t h j l : ℕ} {b f : NR53.Counts}

theorem reserve_cap (a : n ≤ u^12) (l : r ≤ N) :
    reserve r u n m ≤ 1800000*logFactor N*u^20 := by
  have w := logFactor_pos N
  have z : factor r+1 ≤ 4*logFactor N := by
    have := factor_le r
    have := logFactor_mono l
    omega
  have q := Nat.mul_le_mul_right (u^8) (Nat.mul_le_mul z a)
  have b := Nat.mul_le_mul_right (u^15)
    (Nat.mul_le_mul_left 2 (min_le_right n (u^5)))
  have c := Nat.mul_le_mul_right (u^15)
    (Nat.mul_le_mul_left 4 (min_le_right m (3*u^5)))
  have d := Nat.mul_le_mul_right (u^16)
    (Nat.mul_le_mul_left 577152 (min_le_right m (3*u^4)))
  have g := Nat.le_mul_of_pos_left (u^20) w
  unfold reserve
  linarith only [q,b,c,d,g,Nat.zero_le (u^20)]

/-! The W.6 area and watch counters pay for every ordinary transition. -/
theorem gain_cap (a : b.area + coins b ≤ 15000*r*logFactor r) (k : r ≤ u^12)
    (l : r ≤ N) :
    gain r u b ≤ 32000000000*(logFactor N)^2*u^20 := by
  have h : factor r+2116228 ≤ 2116231*logFactor N := by
    have := logFactor_pos N
    have := logFactor_mono l
    have := factor_le r
    omega
  have q : b.area + coins b ≤ 15000*u^12*logFactor N :=
    a.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ k) (logFactor_mono l))
  have z := Nat.mul_le_mul_right (u^8) (Nat.mul_le_mul h q)
  unfold gain
  linarith only [z,Nat.zero_le ((logFactor N)^2*u^20),Nat.zero_le (coins b*u^8)]

/-! The initial endowment and all subsequent area charges fit a common unit bound. -/
section
variable {D : Board F}

theorem save_cap (sz : x.1.rows ≤ u^12) (l : x.1.rows ≤ N)
    (a : b.area + coins b ≤ 15000*x.1.rows*logFactor x.1.rows) :
    wallet x u D + gain x.1.rows u b ≤ 33000000000*(logFactor N)^2*u^20 := by
  have p : (view x D).live.card ≤ x.1.rows := by simpa using card_le_univ (view x D).live
  have j : logFactor N ≤ (logFactor N)^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_left _ (logFactor_pos _)
  have k := (reserve_cap (m:=(view x D).todo) (p.trans sz) l).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ j))
  exact (Nat.add_le_add k (gain_cap a sz l)).trans (by
    rw [← Nat.add_mul,← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

end

/-! Natural counters at the common rate yield the real-valued phase envelope. -/
section
variable (e : Guard.Kit F δ) (z : Solver F δ)

def target (u n : ℕ) :=
  price δ u (far z n) (logs e z+2) (u^20)

def constant :=
  33000000000 + 193*stamp e z

theorem target_nonneg : 0 ≤ target e z u n := price_pos

theorem target_eq :
    target e z u n = (logFactor (far z n):ℝ)^2 * amount e z u n (u^20) := by
  unfold target amount price rate
  rw [pow_add]
  ring

theorem constant_positive : 1 ≤ constant e z := by
  unfold constant
  linarith only [stamp_positive e z,show (0:ℝ) ≤ 5^e.E by positivity]

theorem tokens_price (a : m ≤ 33000000000*(logFactor (far z n))^2*u^20) :
    amount e z u n m ≤ 33000000000*target e z u n := by
  refine (amount_le e z a).trans_eq ?_
  rw [target_eq]
  unfold amount price
  push_cast
  ring

/-! Pay all middle entrances and every special call from the shrinkage inequality. -/
theorem premium_price (a : m ≤ 1) (l : b.special ≤ 96*logFactor (far z n)) :
    (m:ℝ)*premium e z u n + 2*(b.special:ℝ)*premium e z u n ≤
      193*stamp e z*target e z u n := by
  have t : m+2*b.special ≤ 193*(logFactor (far z n))^2 := by
    have j := logFactor_pos (far z n)
    have y := Nat.le_mul_of_pos_left (logFactor (far z n)) j
    rw [pow_two]
    omega
  have q : (m:ℝ)+2*b.special ≤ 193*(logFactor (far z n):ℝ)^2 := by exact_mod_cast t
  rw [← add_mul]
  refine (mul_le_mul_of_nonneg_right q (premium_nonnegative e z)).trans_eq ?_
  rw [target_eq]
  unfold premium amount
  ring

/-! Total non-idle time over every executed prefix. -/
section
variable {D : Board F} {X : Snapshot x.1.rows x.1.pairs x.2.1}

theorem total_time (h : Scope x c u N)
    (v : Opened x c (view x D)) (t : Prefix x.1.matrix c (view x D) X b) :
    held e z x u N D + charge e z x.1.rows u N b ≤
      constant e z*target e z u N := by
  have r : x.1.rows ≤ u^12 := by have := h.space;omega
  have x₀ := r.trans (h.total.trans (extended z N))
  obtain ⟨a,j⟩ := v.bound t
  have y := tokens_price e z (n:=N) (u:=u) (save_cap (D:=D) r x₀ a)
  have l := premium_price e z (n:=N) (u:=u) (b:=b) (available_le x u D)
    (j.trans (Nat.mul_le_mul_left _ (logFactor_mono x₀)))
  unfold amount at y
  rw [price_add] at y
  unfold held charge constant amount
  linarith only [l,y]

end

end

end NR53.Branched.Rescan.Outer
