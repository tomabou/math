import NR15.Flag.Journey

/-! A common linear budget for motions, restarts, and local queries.
Neither the number k of units charged nor the phase bound n is
part of the program input. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Station
open NR53 NR53.Branched NR53.Substitute.Pool
open Consent Finset Tail
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ}
  {t : Digit.Stage F} {s : Digit.Frame F} {n h b k E : ℕ}

def rate (δ : ℝ) (h n k : ℕ) :=
  ((100*(h*h):ℕ):ℝ)^δ * ((10^12*(h*h)*n*k*(logFactor (200*n))^6 : ℕ):ℝ)

variable (d : 0 < δ) (z : Shape t h n b)
section
include d
theorem bill_le : Renew.bill δ h n k ≤ rate δ h n k := by
  unfold Renew.bill rate
  have l := logFactor_pos (200*n)
  gcongr
  all_goals omega

theorem oracle_le : Oracle.fee δ h n k ≤ rate δ h n k := by
  unfold Oracle.fee Renew.bill rate
  rw [mul_assoc]
  have l := logFactor_pos (200*n)
  apply mul_le_mul (Real.rpow_le_rpow (by positivity) (by gcongr; norm_num) d.le) _
    (by positivity) (by positivity)
  · rw [show (1+17*(logFactor (200*n):ℝ)) = ((1+17*logFactor (200*n):ℕ):ℝ) by push_cast; rfl,
      ← Nat.cast_mul,Nat.cast_le]
    calc
      _ ≤ 1000000000*(h*h)*n*k*logFactor (200*n)^2*(18*logFactor (200*n)) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = (1000000000*18)*(h*h)*n*k*logFactor (200*n)^3 := by ring
      _ ≤ _ := by gcongr <;> omega

theorem short_le : Consent.charge δ h n k ≤ rate δ h n k := by
  unfold Consent.charge rate
  have l := logFactor_pos (90*n)
  apply mul_le_mul (Real.rpow_le_rpow (by positivity) (by gcongr; norm_num) d.le) _
    (by positivity) (by positivity)
  · have m := logFactor_mono (show 90*n ≤ 200*n by omega)
    gcongr
    all_goals omega

include z
theorem Shape.room (u : 0 < k) : ((40*(h*h)*n:ℕ):ℝ) ≤ rate δ h n k := by
  have p := z.pos
  have l := logFactor_pos (200*n)
  unfold rate
  refine le_mul_of_one_le_left (by positivity) (Real.one_le_rpow ?_ d.le) |>.trans' ?_
  · exact_mod_cast (show 0 < 100*(h*h) by positivity)
  apply Nat.cast_le.mpr
  exact (Nat.mul_le_mul_right n (Nat.mul_le_mul_right (h*h) (show 40 ≤ 10^12 by norm_num))).trans
    ((Nat.le_mul_of_pos_right _ u).trans (Nat.le_mul_of_pos_right _ (pow_pos l _)))

theorem Shape.prune (u : 0 < k) : Prune.price t ≤ rate δ h n k := by
  refine le_trans ?_ (z.room d u)
  unfold Prune.price
  rw [← Nat.cast_mul,Nat.cast_le]
  have p := z.span
  have v := z.rank
  calc
    _ ≤ 2*(h*h)*(2*n) := by gcongr;omega
    _ = 4*(h*h)*n := by ring
    _ ≤ _ := by gcongr;norm_num

theorem Shape.rows (u : 0 < k) : (t.rows:ℝ) ≤ rate δ h n k := by
  refine le_trans (Nat.cast_le.mpr ?_) (z.room d u)
  have p := z.pos
  have q := z.span
  have y : 0 < n := lt_of_lt_of_le (Nat.mul_pos p p) (by omega)
  exact z.rank.trans ((Nat.le_mul_of_pos_left _ (by decide)).trans
    (Nat.le_mul_of_pos_right _ y))

theorem Shape.one (u : 0 < k) : 1 ≤ rate δ h n k :=
  le_trans (by exact_mod_cast t.bounds.2.1) (z.rows d u)
end

def tickets (d : 0 < δ) (t : Digit.Stage F) (s : Digit.Frame F) (h b : ℕ) :=
  if active t s then b + units d t s h else 1

theorem rate_mono (w : b ≤ k) : rate δ h n b ≤ rate δ h n k := by unfold rate;gcongr
theorem rate_linear (δ : ℝ) (n h k : ℕ) : rate δ h n k = rate δ h n 1 * k := by
  unfold rate;push_cast;ring

variable (u : Starts t s h n b)
include u

theorem Starts.tickets_pos : 0 < tickets d t s h b := by
  have a := u.shape.solid
  unfold tickets
  split <;> omega

theorem Starts.by_block (a : 0 < (t.read s).live.card) (p : b*b ≤ h*E) :
    b ≤ E * block t s h := by
  have v := u.few
  have x : h ≤ b * block t s h := (side_span a).trans (Nat.mul_le_mul_right _ v)
  exact Nat.le_of_mul_le_mul_left
    (p.trans ((Nat.mul_le_mul_right E x).trans (by rw [mul_assoc,mul_comm E]))) u.shape.solid

theorem Starts.by_step (p : b*b ≤ h*E) :
    tickets d t s h b ≤ (E+1)*spent d t s h + 1 := by
  unfold tickets spent
  split
  next a =>
    have g := u.by_block (of_decide_eq_true a) p
    rw [add_mul,one_mul]
    unfold units
    split
    · omega
    split
    · have k := u.shape.wide
      have e := (Nat.le_of_mul_le_mul_left
        (show h * 1 ≤ h * E by rw [mul_one];exact k.trans p) u.shape.pos)
      have z := Nat.le_mul_of_pos_left h e
      have w := u.shape.tight
      omega
    omega
  simp

theorem Starts.by_path (p : b*b ≤ h*E) :
    ∑ i ∈ range (fuel t h), tickets d t (drive d t s h i) h b ≤
      (E+2)*fuel t h := by
  refine le_trans (sum_le_sum (fun i _ => (u.path d i).1.by_step d p)) ?_
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,smul_eq_mul,mul_one]
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ (u.bound d _).le) _).trans_eq (by ring)

theorem Starts.cost (p : b*b ≤ h*E) :
    ∑ i ∈ range (fuel t h), rate δ h n (tickets d t (drive d t s h i) h b) ≤
      rate δ h n ((E+2)*fuel t h) := by
  rw [rate_linear δ n h ((E+2)*_)]
  simp_rw [rate_linear δ n h (tickets d _ _ _ _)]
  rw [← mul_sum,← Nat.cast_sum]
  apply mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (u.by_path d p))
  unfold rate;positivity


end NR15.Flag.Station
