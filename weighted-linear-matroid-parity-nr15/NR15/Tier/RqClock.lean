import NR53.TieLabMidAscentLoop
import NR15.Run.Compile
import NR53.Charge

/-! A clock that gives a slot of length at least m in every interval of 2m slots.
The sum of all allocated durations is bounded by the horizon times its logarithm. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
variable {F : Type} [Field F] [DecidableEq F] {n p j l t r T : ℕ}
  {I : Type*} {B : I → ℝ}

def ticket (n t : ℕ) := ∑ l ∈ range n, t / 2^l * 2^l

def slot (p t : ℕ) := ticket (p+1) (t+1) - ticket (p+1) t

theorem tick_le (n : ℕ) (h : t ≤ j) : ticket n t ≤ ticket n j :=
  sum_le_sum fun _ _ => Nat.mul_le_mul_right _ (Nat.div_le_div_right h)

theorem slot_sum (p n : ℕ) : ∑ t ∈ range n, slot p t = ticket (p+1) n := by
  induction n with
  | zero => simp [ticket]
  | succ n ih =>
    rw [sum_range_succ,ih,slot,Nat.add_sub_of_le (tick_le _ (Nat.le_succ _))]

theorem ticket_le (n t : ℕ) : ticket n t ≤ (logFactor t + 1)*t := by
  have m := tick_le n (le_refl t)
  have b (i) (h : logFactor t+1 ≤ i) : t / 2^i = 0 := by
    apply Nat.div_eq_of_lt
    have q : t + 2 < 2^(logFactor t+1) := Nat.lt_pow_succ_log_self (by decide) _
    exact lt_of_lt_of_le (by omega : t < 2^(logFactor t+1))
      (Nat.pow_le_pow_right (by decide) h)
  have eq : ticket n t = ticket (min n (logFactor t+1)) t := by
    symm
    apply sum_subset (range_mono (min_le_left _ _))
    intro i u v
    rw [mem_range] at u v
    rw [b i (by omega),zero_mul]
  rw [eq]
  calc
    _ ≤ ∑ _i ∈ range (min n (logFactor t + 1)), t :=
      sum_le_sum fun _ _ => Nat.div_mul_le_self _ _
    _ ≤ _ := by simpa using Nat.mul_le_mul_right t (min_le_right n (logFactor t+1))

theorem pays (h : l ≤ p) (u : t/2^l < (t+1)/2^l) : 2^l ≤ slot p t := by
  let f := fun k => (t+1) / 2^k * 2^k
  let g := fun k => t / 2^k * 2^k
  have e : ∑ k ∈ range (p+1), (f k-g k) = slot p t := by
    rw [Finset.sum_tsub_distrib]
    · rfl
    intro k _
    exact Nat.mul_le_mul_right _ (Nat.div_le_div_right (Nat.le_succ t))
  rw [← e]
  apply le_trans _ (single_le_sum (f:=fun k => f k-g k) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (Nat.lt_succ_of_le h)))
  have k := Nat.mul_le_mul_right (2^l) (Nat.succ_le_of_lt u)
  rw [Nat.succ_mul] at k
  unfold f g
  omega

theorem slot_pos (p t : ℕ) : 1 ≤ slot p t := by
  simpa using pays (t:=t) (Nat.zero_le p) (by simp)

theorem slot_soon (u : 0 < n) (v : n ≤ p) (t : ℕ) :
    ∃ j, t ≤ j ∧ j < t + 2*n ∧ n ≤ slot p j := by
  let l := Nat.log 2 n + 1
  have m : l ≤ p := (Nat.log_lt_self 2 u.ne').trans_le v
  have g : n < 2^l := Nat.lt_pow_succ_log_self (by decide) n
  have a : 2^l ≤ 2*n := by
    rw [show l = Nat.log 2 n + 1 from rfl,pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ u.ne')
  let j := (t/2^l+1)*2^l-1
  have w : t < (t/2^l+1)*2^l := by rw [Nat.mul_comm];exact Nat.lt_mul_div_succ t (by omega : 0 < 2^l)
  have y : j+1 = (t/2^l+1)*2^l := Nat.sub_add_cancel (by omega)
  refine ⟨j,by omega,?_,g.le.trans (pays m ?_)⟩
  · have := Nat.div_mul_le_self t (2^l)
    rw [Nat.add_mul,one_mul] at y
    omega
  rw [y,Nat.mul_div_cancel _ (by omega)]
  exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)

def span (p t : ℕ) := slot p (t/2)

def phase (t : ℕ) := decide (t/2*2 = t)
@[simp] theorem phase_even (t : ℕ) : phase (2*t) = true := by simp [phase,mul_comm]
@[simp] theorem phase_odd (t : ℕ) : phase (2*t+1) = false := by
  rw [phase,decide_eq_false_iff_not];omega

theorem span_sum (p t : ℕ) : ∑ j ∈ range (2*t), span p j = 2*ticket (p+1) t := by
  induction t with
  | zero => simp [ticket]
  | succ t ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,span,span,show (2*t+1)/2 = t by omega,
      show 2*t/2 = t by omega,slot]
    have := tick_le (p+1) (show t ≤ t+1 by omega)
    omega

theorem span_soon (u : 0 < n) (v : n ≤ p) (t : ℕ) (b : Bool) :
    ∃ j, t ≤ j ∧ j < t + 4*n + 1 ∧ n ≤ span p j ∧ phase j = b := by
  obtain ⟨j,a,c,m⟩ := slot_soon u v ((t+1)/2)
  cases b
  · exact ⟨2*j+1,by omega,by omega,by rwa [span,show (2*j+1)/2 = j by omega],phase_odd _⟩
  exact ⟨2*j,by omega,by omega,by rwa [span,show 2*j/2 = j by omega],phase_even _⟩

/- The divisor used to evaluate a ticket never needs to exceed the time
itself by more than one.  The state below stores a saturated power, even
when the number of iterations is much larger than the binary length. -/
private theorem capped_term (t d : ℕ) :
    t / min d (t+1) * min d (t+1) = t / d * d := by
  by_cases b : d ≤ t+1
  · rw [min_eq_left b]
  rw [min_eq_right (by omega : t+1 ≤ d), Nat.div_eq_of_lt (Nat.lt_succ_self t),
      Nat.div_eq_of_lt (by omega : t < d)]
  simp

private theorem capped_next (t d : ℕ) :
    min (min d (t+1) * 2) (t+1) = min (d*2) (t+1) := by
  omega

theorem ticket_paid (a : I → ℕ × ℕ) (h : ∀ i, ((a i).1:ℝ)+1 ≤ B i) :
    Paid F a (fun i => ticket ((a i).1+1) (a i).2) B := by
  let c := fun i => (a i).1+1
  let y := fun i j => (ticket j (a i).2,min ((2:ℕ)^j) ((a i).2+1))
  have b : Budget B := fun i => (by simp : (1:ℝ) ≤ ((a i).1:ℝ)+1).trans (h i)
  have q : Fixed F (fun x : ℕ × ℕ => x.1+1) := by circuit
  have z : Fixed F (fun _x : ℕ × ℕ => ((0:ℕ),(1:ℕ))) := by circuit
  have init : Paid F a (fun i => y i 0) B := (z.paid a b).congr fun i => by simp [y,ticket]
  apply Paid.fst (d:=fun i => y i (c i))
  refine Paid.loop (n:=c) (s:=y) b (show Budget (fun _ : I => (1:ℝ)) from fun _ => le_rfl)
    1 (fun i => by simpa [c] using h i) (q.paid a b) init ?_
  have f : Fixed F (fun x : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) =>
      (x.2.1 + x.1.1.2 / x.2.2 * x.2.2,min (x.2.2*2) (x.1.1.2+1))) := by circuit
  exact (f.paid _ (fun _ => le_rfl)).congr (fun i => by simp [y,ticket,sum_range_succ,pow_succ,capped_term,capped_next])

theorem span_paid (a : I → ℕ × ℕ) (h : ∀ i, ((a i).1:ℝ)+1 ≤ B i) :
    Paid F a (fun i => span (a i).1 (a i).2) B := by
  have b : Budget B := fun i => (by simp : (1:ℝ) ≤ ((a i).1:ℝ)+1).trans (h i)
  have x : Fixed F (fun x : ℕ × ℕ => (x.1,x.2/2+1)) := by circuit
  have y : Fixed F (fun x : ℕ × ℕ => (x.1,x.2/2)) := by circuit
  have z : Fixed F (fun x : ℕ × ℕ => x.1 - x.2) := by circuit
  exact (((x.paid a b).seq (ticket_paid _ h)).pair
    ((y.paid a b).seq (ticket_paid _ h))).thenFixed z b

end NR53.Repair.Actual.Middle.Veil
