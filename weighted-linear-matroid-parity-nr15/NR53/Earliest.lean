import NR53.Argmax
import NR53.FixedLogic

/-! Constant-rate constraints and a scalar minimum. The division
only occurs for slope minus two. Slopes that do not decrease
the slack impose no restriction inside the given horizon. -/
set_option autoImplicit false
namespace NR53

def allowedFor (q : ℕ) (b s : ℤ) : ℕ :=
  if 0 ≤ s then q else if s = -1 then b.toNat else b.toNat / 2

theorem allowed_iff {t q : ℕ} {b s : ℤ} (h : t ≤ q) (d : 0 ≤ b) (v : -2 ≤ s) :
    t ≤ allowedFor q b s ↔ 0 ≤ b + (t:ℤ)*s := by
  unfold allowedFor
  split
  next a => exact iff_of_true h (add_nonneg d (mul_nonneg (by omega) a))
  next n =>
    split
    next e => rw [e]; omega
    next e => rw [show s = -2 by omega]; omega

def leastTime (q n : ℕ) (f : ℕ → ℕ) :=
  scan q (fun i a => if f i < a then f i else a) n

theorem least_iff (q n : ℕ) (f : ℕ → ℕ) (t : ℕ) :
    t ≤ leastTime q n f ↔ t ≤ q ∧ ∀ i < n, t ≤ f i := by
  induction n with
  | zero => simp [leastTime,scan]
  | succ n ih =>
    change t ≤ (if f n < leastTime q n f then f n else leastTime q n f) ↔ _
    rw [show (if f n < leastTime q n f then f n else leastTime q n f) =
      min (f n) (leastTime q n f) by split <;> omega,le_min_iff,ih,Nat.forall_lt_succ_right]
    tauto

variable {F X : Type} [Field F] [DecidableEq F]
  {I : Type*} {T : I → ℝ}

theorem Fixed.allowedFor {q : X → ℕ} {b s : X → ℤ}
    (u : Fixed F q) (h : Fixed F b) (v : Fixed F s) :
    Fixed F (fun i => NR53.allowedFor (q i) (b i) (s i)) :=
  .by_test ((Fixed.int 0).le v) u
    (.by_test (v.sameInt (.int (-1))) h.clip (h.clip.quot (.num 2)))

theorem Fixed.minimum {q n : X → ℕ} {f : X × ℕ → ℕ}
    (u : Fixed F q) (h : Fixed F n) (v : Fixed F f)
    (a : I → X) (b : Budget T) (l : ∀ i, (n (a i) : ℝ) ≤ T i) :
    Paid F a (fun i => leastTime (q (a i)) (n (a i)) (fun j => f (a i,j))) T := by
  have y := Fixed.var (F := F) (X := (X × ℕ) × ℕ)
  have z := y.fst.seq v
  exact h.payScan u (.by_test (z.lt y.snd) z y.snd) a b l

end NR53
