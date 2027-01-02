import NR53.AlarmFlip
import NR53.AlarmDelay

/-! The clock ceiling needs only the initial absolute price bound and twice the horizon. Neither the number of probes nor the number of future basis changes enters the ceiling. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j r s t w c l d : ℕ}
variable {h : ℕ} {b b' : Bool}
variable {u : Plan} {z : Banks} {P : Clocks} {K : Keys} {x y : Addr}
variable {D D' : ℤ} {r₀ : Addr → Bool}
variable {f : Result} {a₀ : Record} {L : Keys}
variable {Q V : Bool → ℕ → ℤ} {B : Grid F}
variable {q : ℕ × ℕ} {v : ℤ} {V' : Axis}

def Ceiling (u : Plan) (t h : ℕ) (Q : Axis) :=
  ∀ b i, i < sources u b → intercept t (Q b i) + 2*(h:ℤ) < u.1

theorem Ceiling.strict (a : Ceiling u t h Q) (l : i < sources u b) :
    intercept t (Q b i) < u.1 := by have := a _ _ l;omega

theorem Ceiling.advance (a : Ceiling u t h Q) (w : d+k ≤ h) (e : Speeds u V) :
    Ceiling u (t+d) k (flow Q V d) := by
  intro b i l
  have r := (e b i l).2
  have f : (d:ℤ)*V b i ≤ d := by
    simpa using mul_le_mul_of_nonneg_left r (Int.natCast_nonneg d)
  specialize a _ _ l
  unfold flow move intercept at *
  omega

theorem Room.less (a : Room u P h) (v : d ≤ h) : Room u P d := by
  intro b i l
  have := a b i l
  omega

theorem Room.adjust (a : Room u P h) : Room u (shifted P b q v) h := by
  intro c j l
  specialize a c j l
  rw [shifted]
  by_cases g : c = !b
  · subst c
    rw [same_side,pace];split <;> exact a
  rw [other_side _ _ g];exact a

theorem Room.advance (a : Room u P h) (w : d+k ≤ h) :
    Room u (laterBoth P d) k := by
  intro c j l
  specialize a c j l
  rw [later_side,later]
  have f : (d:ℤ)*(level (side P c j).1:ℤ) ≤ (d:ℤ)*2 :=
    mul_le_mul_of_nonneg_left (by have := level_lt (side P c j).1;omega) (by positivity)
  dsimp only
  omega

/-! A linear pass computes the radius of the initial prices. The shared offset is the sum of both nonnegative radii plus twice the horizon plus one. -/
section
variable {E : ℤ} {Y : Twin (Mem ℤ)} {p₀ : Mem ℤ}

def radius (p : Mem ℤ) := scan (0:ℤ) (fun j w => max w |p j|)
def bound (m n h : ℕ) (Y : Twin (Mem ℤ)) : ℤ :=
  radius Y.1 m + radius Y.2 n + ((h:ℤ)+h) + 1

theorem rad_pos : 0 ≤ radius p₀ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (le_max_left _ _)

theorem rad_bound (l : i < n) : |p₀ i| ≤ radius p₀ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with e|g
    · subst i;exact le_max_right _ _
    · exact (ih g).trans (le_max_left _ _)

theorem bound_pos : 2*(h:ℤ) < bound m n h Y := by
  have := rad_pos (n:=m) (p₀:=Y.1)
  have := rad_pos (n:=n) (p₀:=Y.2)
  unfold bound;omega

theorem bound_at (l : i < (if b then m else n)) :
    |side Y b i| + 2*(h:ℤ) < bound m n h Y := by
  have a := rad_pos (n:=m) (p₀:=Y.1)
  have c := rad_pos (n:=n) (p₀:=Y.2)
  unfold bound
  cases b
  · change i < n at l
    change |Y.2 i| + _ < _
    have := rad_bound (p₀:=Y.2) l
    omega
  · change i < m at l
    change |Y.1 i| + _ < _
    have := rad_bound (p₀:=Y.1) l
    omega

theorem fixed_abs {g : X → ℤ} (v : Fixed F g) :
    Fixed F (fun i => |g i|) := by
  apply (((Fixed.int 0).le v).by_test v ((Fixed.int 0).minus v)).congr
  intro i
  by_cases h : 0 ≤ g i
  · simp [h,abs_of_nonneg h]
  · simp [h,abs_of_neg (lt_of_not_ge h)]

theorem fixed_max {g f : X → ℤ} (v : Fixed F g) (l : Fixed F f) :
    Fixed F (fun i => max (g i) (f i)) :=
  ((v.le l).by_test l v).congr (by intro i;rw [max_def])

end

end NR53.Alarm
