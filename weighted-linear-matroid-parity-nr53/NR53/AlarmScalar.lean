import NR53.Earliest
import NR53.TourCost

/-! P.19. Combine both kinds of decreasing contact in one directed clock. At registration store the intercept of the active endpoint. Every opposite endpoint uses the same increasing quantity, with slope zero, one or two. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm
open Finset

section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j h r s t w c l d : ℕ}
variable {x y a b u v f g E : ℤ}

def slope (b : ℤ) := (1-b).toNat
def Rate (b : ℤ) := -1 ≤ b ∧ b ≤ 1
def intercept (t : ℕ) (x : ℤ) := (t:ℤ) + x
def progress (t : ℕ) (y : ℤ) := (t:ℤ) - y
def move (x a : ℤ) (d : ℕ) := x + d*a

theorem slope_cast (e : Rate b) : (slope b:ℤ) = 1-b := by unfold slope Rate at *;omega
theorem slope_lt (e : Rate b) : slope b < 3 := by unfold slope Rate at *;omega
theorem slope_pos (e : Rate b) : 0 < slope b ↔ -1+b < 0 := by unfold slope Rate at *;omega

theorem intercept_eq :
    intercept (t+d) (move x (-1) d) = intercept t x := by unfold intercept move;omega

theorem progress_eq (e : Rate b) :
    progress (t+d) (move y b d) = progress t y + d*(slope b:ℤ) := by
  unfold progress move
  rw [slope_cast e]
  push_cast;ring

theorem slack : intercept t x - progress t y = x+y := by unfold intercept progress;omega

theorem slack_eq (e : Rate b) :
    move x (-1) d + move y b d = intercept t x - progress t y - d*(slope b:ℤ) := by
  rw [slack,slope_cast e];unfold move;ring

theorem decreasing (e : Rate a) (v : Rate b) :
    a+b < 0 ↔ (a = -1 ∧ 0 < slope b) ∨ (b = -1 ∧ 0 < slope a) := by
  rw [slope_pos e,slope_pos v]
  unfold Rate at *;omega

def doubled (m : ℤ) (s : ℕ) := if s = 1 then 2*m else m

theorem crossing (e : Rate b) (p : 0 < slope b) (m : ℤ) :
    (d:ℤ)*slope b ≤ m ↔ 2*d ≤ doubled m (slope b) := by
  have t := slope_lt e
  have v : slope b = 1 ∨ slope b = 2 := by omega
  rcases v with q|q <;> rw [q,doubled] <;> norm_num
  omega

theorem crossing_eq (e : Rate b) (p : 0 < slope b) (m : ℤ) :
    (d:ℤ)*slope b = m ↔ 2*d = doubled m (slope b) := by
  have t := slope_lt e
  have v : slope b = 1 ∨ slope b = 2 := by omega
  rcases v with q|q <;> rw [q,doubled] <;> norm_num
  omega

theorem allowed (e : Rate b) (p : 0 < slope b) (z : 0 ≤ x+y) (l : d ≤ k) :
    d ≤ allowedFor k (x+y) (-1+b) ↔ 2*(d:ℤ) ≤ doubled (intercept t x-progress t y) (slope b) := by
  rw [allowed_iff l z (by unfold Rate at *;omega),← crossing e p,slack,slope_cast e]
  constructor <;> intro h <;> linarith

end

/-! For one target keep one key per opposite source. An active source uses a positive reversed intercept. The zero key is reserved for absent or expired registrations. -/
section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j r s t w c l d : ℕ}
variable {x y a b u v f g E : ℤ}
open Tournament
variable {R : Mem ℤ} {live : Mem Bool} {z : Mem ℕ}

def index (E R : ℤ) := (E-R).toNat
def key (E : ℤ) (R : Mem ℤ) (live : Mem Bool) (i : ℕ) :=
  if live i then index E (R i) else 0

structure Head (n : ℕ) (E : ℤ) (R : Mem ℤ) (live : Mem Bool) (z : Mem ℕ) : Prop where
  ceiling : ∀ i < n, live i = true → R i < E
  good : Good n (key E R live) z

theorem decode (e : u < E) : E-(index E u:ℤ) = u := by unfold index;omega

namespace Head
variable (h : Head n E R live z)
include h

end Head

end

/-! All time arithmetic, registrations and candidate comparisons use scalar integer instructions, including doubling and conversion to nonnegative scores. -/
section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j h r s t w c l d : ℕ}
variable {x : I → X} {t₁ d₁ j₁ i₁ : X → ℕ} {p₁ b₁ e₁ y₁ : X → ℤ} {f : X → Bool}

theorem fixed_index (a : Fixed F e₁) (l : Fixed F p₁) :
    Fixed F (fun x => index (e₁ x) (p₁ x)) := (a.minus l).clip

theorem fixed_intercept (a : Fixed F t₁) (b : Fixed F p₁) :
    Fixed F (fun x => intercept (t₁ x) (p₁ x)) := a.asInt.plus b

theorem fixed_progress (a : Fixed F t₁) (b : Fixed F p₁) :
    Fixed F (fun x => progress (t₁ x) (p₁ x)) := a.asInt.minus b

theorem fixed_slope (a : Fixed F b₁) : Fixed F (fun x => slope (b₁ x)) :=
  ((Fixed.int 1).minus a).clip

theorem fixed_doubled (a : Fixed F p₁) (b : Fixed F j₁) :
    Fixed F (fun x => doubled (p₁ x) (j₁ x)) :=
  ((b.eq (Fixed.num 1)).by_test (a.plus a) a).congr (by intro i;simp [doubled,two_mul])

end

end NR53.Alarm
