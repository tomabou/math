import NR15.Flag.OracleShape
import NR15.Flag.OracleCharge

/-! Numerical cost of the stationary query in terms of the common
digit dimensions and the adjustable gain budget. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Oracle
open NR53 NR53.Rack NR53.Ordinary NR53.Ordinary.Route NR53.Branched
open NR53.Packing NR53.Recovery NR53.Branched.Restitch
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ}
  {v : Reading F} {z : Region} {h n b : ℕ}

theorem cost_le (δ : ℝ) (h n b : ℕ) :
    amount δ (40*(h*h)) (200*n) b ≤ Renew.bill δ h n b := by
  unfold amount multiplier Renew.bill
  push_cast
  ring_nf
  gcongr
  norm_num

structure Room (h n b : ℕ) (v : Reading F) : Prop where
  rows : v.rows ≤ h*h
  pairs : v.pairs+h*h ≤ n
  high : v.height ≤ 2*(h*h)
  wide : v.size ≤ 2*n
  dim : (rack v.plan).r ≤ 5*v.height
  solid : 0 < h
  room : h ≤ b*b
  all : v.2.2.2.2.2 = true → h ≤ b

variable (q : Room h n b v) (d : 0 < δ)
include q d

theorem Room.page :
    41020*Rounds.trimmedPage δ (40*(h*h)) (200*n) ≤ Renew.bill δ h n b :=
  Renew.bound q.solid q.room _ _

theorem Room.data :
    ((40*(h*h):ℕ):ℝ)*(200*n:ℕ) ≤ Renew.bill δ h n b := by
  have p : 0 < 40*(h*h) := by have := q.solid;positivity
  have f := WideChoice.cover p (t:=200*n) (show (2:ℝ) ≤ 9/4+δ by linarith)
  have z := mul_le_mul_of_nonneg_right f
    (show 0 ≤ (logFactor (200*n):ℝ)^2 by positivity)
  refine le_trans ?_ (q.page d)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left z (by positivity))
  have y := one_le_pow₀ (Nat.one_le_cast.mpr (logFactor_pos (200*n)) :
    1 ≤ (logFactor (200*n):ℝ)) (n:=2)
  exact (le_mul_of_one_le_right (by positivity) y).trans (le_mul_of_one_le_left (by positivity)
    (by norm_num))

theorem Room.capacity : (200*n:ℕ) ≤ (Renew.bill δ h n b:ℝ) := by
  have p : 0 < 40*(h*h) := by have := q.solid;positivity
  exact (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr p)).trans (q.data d)

theorem Room.target (a : z.m = 2*v.height+1) (f : z.N ≤ 12*(v.size+1)) :
    Recovery.target δ z.m z.N ≤ Renew.bill δ h n b := by
  have k := q.high
  have l := q.wide
  have p := q.pairs
  have g := Nat.mul_pos q.solid q.solid
  have y : 40*(h*h) ≤ 200*n := by omega
  refine (target_mono d (show z.m ≤ 40*(h*h) by omega)
    (show z.N ≤ 200*n by omega)).trans ?_
  refine le_trans ?_ (q.page d)
  have h₀ := WideChoice.nonneg (9/4+δ) (40*(h*h)) (200*n)
  have l₀ : (logFactor (40*(h*h)):ℝ) ≤ logFactor (200*n) := Nat.cast_le.mpr (logFactor_mono y)
  unfold Recovery.target Rounds.trimmedPage
  rw [sq,← mul_assoc (WideChoice.tariff _ _ _)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l₀ h₀) (by positivity)).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem Room.init : v.time ≤ Renew.bill δ h n b := by
  have k := q.high
  have l := q.wide
  have p := q.pairs
  have g := Nat.mul_pos q.solid q.solid
  have n₁ : v.size+1 ≤ 200*n := by omega
  have n₂ : v.height+1 ≤ 40*(h*h) := by omega
  refine le_trans ?_ (q.data d)
  rw [mul_comm]
  change ((v.size:ℝ)+1)*(v.height+1) ≤ _
  exact_mod_cast Nat.mul_le_mul n₁ n₂

theorem Room.span : (Window.span v:ℝ)+1 ≤ Renew.bill δ h n b := by
  have p := q.pairs
  have r := q.rows
  have g := Nat.mul_pos q.solid q.solid
  refine le_trans ?_ (q.capacity d)
  exact_mod_cast (show Window.span v+1 ≤ 200*n by unfold Window.span;omega)

theorem Room.fit (l : legal v.plan z) (a : z.m = 2*v.height+1) (f : z.N ≤ 12*(v.size+1))
    (s : spanSize (rack v.plan).baseInput ≤ 13*v.size) (u : gain v.plan ≤ b) :
    Fit δ v.plan z (Renew.bill δ h n b) := by
  have k := q.high
  have k₀ := q.dim
  have w := q.wide
  have p := q.pairs
  have r := q.rows
  have g := Nat.mul_pos q.solid q.solid
  have t : (rack v.plan).r ≤ 40*(h*h) := by omega
  have n₀ : spanSize (rack v.plan).baseInput ≤ 200*n := by omega
  refine ⟨?_,?_,?_,q.target d a f,?_⟩
  · refine le_trans ?_ (q.capacity d)
    change (v.size:ℝ)+v.rows+1 ≤ _
    exact_mod_cast (show v.size+v.rows+1 ≤ 200*n by omega)
  · exact (mul_le_mul (Nat.cast_le.mpr t) (Nat.cast_le.mpr n₀)
      (by positivity) (by positivity)).trans (q.data d)
  · have z : 1 ≤ b := by have := q.solid;have k := q.room;by_contra! x; interval_cases b;omega
    refine (step_bound d l.1 t n₀ u z ?_).trans (cost_le ..)
    intro x
    have m := q.all x
    have n := Nat.mul_le_mul m m
    nlinarith only [t,n,Nat.zero_le (b*b)]
  · change ((v.rows:ℝ)+v.pairs+1) ≤ _
    rw [← Nat.cast_add]
    exact q.span d

end NR15.Flag.Oracle

