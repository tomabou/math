import URatTrace
import UTermination

/-!
# Euclidean division counts for rational gates

The first argument is the absolute raw denominator and the second is
the absolute raw numerator. A round divides the second by the first,
then replaces the pair by the remainder and the previous first argument.
The list records one quotient and remainder per round. It serves as
proof instrumentation and need not be stored during normalization.
-/
set_option autoImplicit false
namespace SymbolicRank
namespace RatTrace

structure Division where
  divisor : ℕ
  dividend : ℕ
  quotient : ℕ
  remainder : ℕ

structure Division.Checked (t : Division) (M : ℕ) : Prop where
  positive : 0 < t.divisor
  quotient : t.quotient = t.dividend / t.divisor
  remainder : t.remainder = t.dividend % t.divisor
  equation : t.divisor * t.quotient + t.remainder = t.dividend
  proper : t.remainder < t.divisor
  divisor_le : t.divisor ≤ M
  dividend_le : t.dividend ≤ M
  quotient_le : t.quotient ≤ M
  product_le : t.quotient * t.divisor ≤ M
  remainder_le : t.remainder ≤ M

structure GcdTrace where
  value : ℕ
  rounds : List Division

/-- Euclidean recursion with no division when the first argument is zero. -/
def gcdRun (a b : ℕ) : GcdTrace :=
  if _h : a = 0 then ⟨b,[]⟩ else
    let r := b % a
    let tail := gcdRun r a
    ⟨tail.value,⟨a,b,b/a,r⟩ :: tail.rounds⟩
termination_by a
decreasing_by exact Nat.mod_lt b (Nat.pos_of_ne_zero _h)

theorem gcdRun_zero (b : ℕ) : gcdRun 0 b = ⟨b,[]⟩ := by
  rw [gcdRun,dif_pos rfl]

theorem gcdRun_step {a : ℕ} (h : a ≠ 0) (b : ℕ) :
    gcdRun a b =
      ⟨(gcdRun (b%a) a).value,⟨a,b,b/a,b%a⟩ :: (gcdRun (b%a) a).rounds⟩ := by
  rw [gcdRun,dif_neg h]

theorem gcdRun_value (a b : ℕ) : (gcdRun a b).value = a.gcd b := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases h : a = 0
    · subst a
      rw [gcdRun_zero,Nat.gcd_zero_left]
    · rw [gcdRun_step h,Nat.gcd_rec]
      exact ih (b%a) (Nat.mod_lt b (Nat.pos_of_ne_zero h)) a

/-- After two rounds, the new first argument is strictly below half
the previous one. If the first remainder vanishes only one round runs. -/
theorem two_rounds {a r : ℕ} (positive : 0 < r) (smaller : r < a) :
    2 * (a % r) < a := by
  by_cases h : 2 * r ≤ a
  · have := Nat.mod_lt a positive
    omega
  · rw [Nat.mod_eq_sub_mod smaller.le,Nat.mod_eq_of_lt (by omega)]
    omega

/-- The count depends only on a bound for the initial divisor. The
initial dividend can be arbitrarily large or zero. -/
theorem gcdRun_length {a L : ℕ} (b : ℕ) (bound : a ≤ 2^L) :
    (gcdRun a b).rounds.length ≤ 2*L + 1 := by
  induction L generalizing a b with
  | zero =>
    rw [pow_zero] at bound
    rcases Nat.eq_zero_or_pos a with zero | pos
    · subst a
      simp [gcdRun_zero]
    · have one : a = 1 := by omega
      subst a
      rw [gcdRun_step (by decide : 1 ≠ 0)]
      simp [Nat.mod_one,gcdRun_zero]
  | succ L ih =>
    by_cases za : a = 0
    · subst a
      simp [gcdRun_zero]
    rw [gcdRun_step za]
    by_cases zr : b % a = 0
    · simp [zr,gcdRun_zero]
    rw [gcdRun_step zr]
    have half := two_rounds (Nat.pos_of_ne_zero zr) (Nat.mod_lt b (Nat.pos_of_ne_zero za))
    rw [pow_succ] at bound
    have rest := ih (a := a % (b % a)) (b % a) (by omega)
    simp only [List.length_cons]
    omega

/-- Each position in the trace is a reachable Euclidean state.
In particular a terminal zero divisor never produces a trace entry. -/
theorem Reduction.checked {d n : ℤ} {M a b : ℕ} (h : Reduction n d M)
    (reachable : Euclid d.natAbs n.natAbs a b) :
    ∀ t ∈ (gcdRun a b).rounds, t.Checked M := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases za : a = 0
    · subst a
      simp [gcdRun_zero]
    have pos := Nat.pos_of_ne_zero za
    have lt := Nat.mod_lt b pos
    rw [gcdRun_step za]
    intro t ht
    rcases List.mem_cons.mp ht with rfl | rest
    · obtain ⟨ha,hb,hq,hp,hr⟩ := h.steps _ _ reachable
      exact ⟨pos,rfl,rfl,Nat.div_add_mod b a,lt,ha,hb,hq,hp,hr⟩
    · exact ih _ lt (reachable.step za) t rest

end RatTrace

/-- A bound on the unreduced gate temporaries gives both the exact
gcd and the number and sizes of quotient-remainder rounds. -/
theorem Gate.TempBound.euclidean {op : Gate} {x y : ℚ} {D : ℕ}
    (h : op.TempBound x y D) :
    let d := op.rawDen x y
    let n := op.rawNum x y
    let g := RatTrace.gcdRun d.natAbs n.natAbs
    g.value = d.gcd n ∧ g.rounds.length ≤ 4*D+1 ∧
      ∀ t ∈ g.rounds, t.Checked (2^(2*D+1)) := by
  dsimp only
  refine ⟨(RatTrace.gcdRun_value ..).trans (Int.gcd_def _ _).symm,?_,
    h.normalize.checked .start⟩
  exact (RatTrace.gcdRun_length _ h.denominator).trans (by omega)

/-- Along a safe rational execution the counted Euclidean run yields
the positive common divisor used in both exact divisions. -/
theorem Uniform.Job.GateBits.euclidean {op : Gate} {x y : ℚ} {D : ℕ}
    (h : Uniform.Job.GateBits op x y D) :
    let d := op.rawDen x y
    let n := op.rawNum x y
    let g := RatTrace.gcdRun d.natAbs n.natAbs
    g.value = d.gcd n ∧ 0 < g.value ∧ g.rounds.length ≤ 4*D+1 ∧
      (∀ t ∈ g.rounds, t.Checked (2^(2*D+1))) ∧
      (op.eval x y).num = d.sign * n / (g.value : ℤ) ∧
      (op.eval x y).den = d.natAbs / g.value := by
  obtain ⟨eq,count,valid⟩ := h.temporary.euclidean
  obtain ⟨pos,num,den⟩ := h.reduced
  dsimp only
  rw [eq]
  exact ⟨rfl,pos,count,valid,num,den⟩

end SymbolicRank

#print axioms SymbolicRank.RatTrace.gcdRun_length
#print axioms SymbolicRank.Gate.TempBound.euclidean
#print axioms SymbolicRank.Uniform.Job.GateBits.euclidean

namespace SymbolicRank.Uniform
variable {A : Type}

/-- Only for the binary analysis. Count Euclidean rounds of the elementary
cross-product implementation, following exactly the selected path. -/
def Job.divisions : Job A → Tape ℚ → ℕ
  | .ret _, _ => 0
  | .gate op a b k, s =>
    let x := s.read a
    let y := s.read b
    let d := op.rawDen x y
    let n := op.rawNum x y
    (RatTrace.gcdRun d.natAbs n.natAbs).rounds.length +
      (k s.next).divisions (s.push (op.eval x y))
  | .test a k, s => (k (decide (s.read a = 0))).divisions s
  | .advance k, s => (k ()).divisions s

theorem Stops.divisions {p : Job A} {s t : Tape ℚ} {x : A} {e : Events} {D : ℕ}
    (fin : Stops p s t x e) (safe : p.BitSafe s D) :
    p.divisions s ≤ e.gates * (4*D+1) := by
  induction fin with
  | done => exact Nat.zero_le _
  | gate _ _ _ _ ih =>
    rw [Job.BitSafe] at safe
    obtain ⟨_,_,limit,_⟩ := safe.2.2.1.euclidean
    rw [Job.divisions,Events.gate]
    dsimp only
    rw [Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih safe.2.2.2) limit
  | test _ _ ih =>
    rw [Job.BitSafe] at safe
    exact ih safe.2.2
  | advance _ ih =>
    rw [Job.BitSafe] at safe
    exact ih safe

end SymbolicRank.Uniform

