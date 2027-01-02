import NR15.Root.MileageBudget

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Mileage
open NR53 Real Finset NR15.Root.Vault
open NR15.Root.Board.Phase
variable {R N G m q W a b t k i j w y d u r : ℕ} {ε : ℝ}

variable {s : Scale N R G ε} {f : Bool} {l H U c m' q' W' : ℕ}

variable {o H' : ℕ}
variable (p : Sizes N R G o m q u b t) (a₀ : Charge R G W m q u d H)
    (e : Scale N R G ε)
include p a₀ e

theorem effort_bound :
    (G:ℝ)*effort R m q ≤ 6*(load R G W + use R G (count R G m d)) ∧
    (G^5 < R → (G:ℝ)*effort R u 0 ≤ 6*(load R G W + use R G (count R G m d))) := by
  unfold count load use
  split
  next h =>
    obtain ⟨x,y,z⟩ := a₀.light h
    have c : 0 ≤ (R:ℝ)*√(G:ℝ) := by positivity
    have b := e.effort_short (m:=u) h (p.width.early h) x
    have f : effort R m q ≤ effort R u q := by
      unfold effort draw
      exact add_le_add (add_le_add (Nat.cast_le.mpr y)
        (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.cast_le.mpr y)) (by positivity)))
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr y) (by positivity))
    have q₀ := e.effort_short (m:=u) (q:=0) h (by simp) (Nat.zero_le _)
    have r := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr z) (sqrt_nonneg (R:ℝ))
    push_cast
    constructor
    · linarith only [r,c,b,mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α:=ℝ) G),
        show 0 ≤ √(R:ℝ)*(W:ℝ) by positivity]
    intro _
    linarith only [r,c,q₀,show 0 ≤ √(R:ℝ)*(W:ℝ) by positivity]
  next h =>
    have x := p.width.other (not_lt.mp h)
    split
    next y =>
      obtain ⟨m₀,u₀,_⟩ := a₀.mid (not_lt.mp h) y
      have c : 0 ≤ √(R:ℝ)*W := by positivity
      constructor
      · linarith only [c,e.effort_middle y x m₀]
      intro _
      linarith only [c,e.effort_middle (q:=0) y (by simp) u₀]
    next y =>
      refine ⟨?_,fun p => False.elim (y p)⟩
      linarith only [mul_le_mul_of_nonneg_left (e.effort_late x m) (Nat.cast_nonneg (α:=ℝ) G),
        show 0 ≤ √(R:ℝ)*W by positivity,show 0 ≤ (R:ℝ)*√(G:ℝ) by positivity,
        show 0 ≤ √(R:ℝ)*G*m by positivity]

theorem build_bound :
    (G:ℝ)*buildFee R G o m q u ε ≤
      96*unit N R ε*(load R G W + use R G (count R G m d)) := by
  let v := load R G W + use R G (count R G m d)
  have z := mul_le_mul_of_nonneg_left (e.menu_bound p.now p.fit p.room q)
    (Nat.cast_nonneg (α:=ℝ) G)
  have x := mul_le_mul_of_nonneg_left (effort_bound p a₀ e).1 (unit_nonneg N R ε)
  have b : 0 ≤ unit N R ε * v := mul_nonneg (unit_nonneg ..)
    (add_nonneg (load_nonneg ..) (use_nonneg ..))
  rw [buildFee]
  split
  next h =>
    have y := mul_le_mul_of_nonneg_left ((effort_bound p a₀ e).2 h) (unit_nonneg N R ε)
    have w := mul_le_mul_of_nonneg_left (e.menu_bound p.compact p.cap p.room 0)
      (Nat.cast_nonneg (α:=ℝ) G)
    push_cast
    linarith only [z,x,w,y]
  simp only [add_zero]
  unfold v at b
  linarith only [b,x,z]

end NR15.Root.Mileage
