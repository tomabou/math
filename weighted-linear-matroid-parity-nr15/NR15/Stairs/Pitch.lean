import NR15.Tenure.Latest

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Stairs


open NR53 NR15.Tenure
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n p k i j u v x y s t l r : ℕ}
  {c e : Mem ℕ}

structure Pitch where
  N : ℕ
  H : ℕ
  a : ℕ
  P : ℕ
  L : ℕ
  d : ℕ
  M : ℕ → ℕ
  rows : ℕ

namespace Pitch

variable (h : Pitch)

def b := h.a+8*h.d+16
def near (i : ℕ) := h.a+4*i+2
def far (i : ℕ) := h.a+8*h.d+8-4*i

def height : ℕ → ℕ
  | 0 => 0
  | i+1 => 64*h.L*h.P^(i+1)

def slice := 1024*h.L

def time (c : Mem ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => h.slice*(c i+1)

def depth (i : ℕ) := 2*h.height i
def span (i : ℕ) := 4*h.height i

theorem sizes (q : i ≤ h.d) :
    h.a+2 ≤ h.near i ∧ h.near i + 6 ≤ h.far i ∧ h.far i + 4 < h.b := by
  unfold near far b;omega

theorem gap (q : i < h.d) :
    h.near i + 4 = h.near (i+1) ∧ h.far (i+1) + 4 = h.far i := by
  unfold near far;omega

theorem window : h.height i ≤ 64*h.L*h.P^i := by
  cases i <;> simp [height]

theorem extrapolate : 2*h.span i ≤ h.slice*h.P^i := by
  have y := congrArg (· * h.P^i) (show 1024*h.L = 16*(64*h.L) by omega)
  unfold span slice
  rw [y,mul_assoc]
  have := h.window (i:=i)
  omega

theorem meter (h : Pitch) : h.slice ≤ h.time c (i+1) := by
  rw [time]
  exact Nat.le_mul_of_pos_right _ (by omega)

structure Valid : Prop where
  big : 1048576 ≤ h.P
  pos : 0 < h.L

variable {h}

theorem Valid.lapse (z : h.Valid) (w : Fresh h.P h.d c) (q : i ≤ h.d) :
    16*h.time c i ≤ h.height i := by
  cases i with
  | zero => simp [height,time]
  | succ i =>
    have b := z.big
    have g := w i q
    have l : 1 ≤ h.P^i := Nat.one_le_pow _ _ (by omega)
    have a : 256*(c i+1) ≤ h.P^i*h.P :=
      le_trans (show _ ≤ h.P^i*1048576 by omega) (Nat.mul_le_mul_left _ b)
    rw [time,slice,height,pow_succ]
    exact le_trans (le_of_eq (by ring : 16*(1024*h.L*(c i+1)) = 64*h.L*(256*(c i+1))))
      (Nat.mul_le_mul_left _ a)

theorem Valid.next (z : h.Valid) (i : ℕ) :
    1048576*(h.height i+1) ≤ 2*h.height (i+1) := by
  have b := z.big
  have s : 0 < 64*h.L*h.P^i := by have b₁ := z.pos; have h₁ : 0 < h.P := (by omega); positivity
  have l := Nat.mul_le_mul_left (64*h.L*h.P^i) b
  have x := h.window (i:=i)
  rw [height,pow_succ,←mul_assoc (64*h.L)]
  omega

end Pitch


end NR15.Stairs
