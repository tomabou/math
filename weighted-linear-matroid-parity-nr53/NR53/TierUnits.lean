import NR53.TierSize
import NR53.TierProgram

/-! The four prices in the same units, with exact integral powers. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Interval
open Finset
open scoped symmDiff
variable {r p h u B L k q m N : ℕ} {P : Type} [DecidableEq P]
  {F : Type} [Field F] {δ : ℝ} {I : Type*}
  {J K E Z : Selection p} {S T : Selection h}
open Ordinary.Route

def high (u : ℕ) := u^16
def mid (u g : ℕ) := u^14+g*u^12
def low (u g : ℕ) := (g+1)*u^15
def whole (u : ℕ) := u^20

def rate (δ : ℝ) (u N : ℕ) := multiplier δ (u^12) N

theorem price_eq {i : ℕ} {g : ℝ} (u : ℕ) (e : 12*g = i) :
    ((↑(u^12):ℝ)^g) = (↑(u^i):ℝ) := by
  rw [Nat.cast_pow,Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg _)]
  norm_num only [Nat.cast_ofNat]
  rw [e,Real.rpow_natCast]

theorem high_eq (δ : ℝ) (u N : ℕ) :
    upperTime δ (u^12) N = (high u:ℝ)*rate δ u N := by
  rw [upperTime,price_eq (i:=16) _ (by norm_num)]
  rfl

theorem mid_eq (δ : ℝ) (u N g : ℕ) :
    middleTime δ (u^12) N g = (mid u g:ℝ)*rate δ u N := by
  rw [middleTime,price_eq (i:=14) _ (by norm_num)]
  unfold mid rate
  rw [Nat.cast_add,Nat.cast_mul]

theorem low_eq (δ : ℝ) (u N g : ℕ) :
    lowerTime δ (u^12) N g = (low u g:ℝ)*rate δ u N := by
  rw [lowerTime,price_eq (i:=15) _ (by norm_num)]
  unfold low rate
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]

theorem whole_eq (δ : ℝ) (u N : ℕ) :
    phaseTime δ (u^12) N = (whole u:ℝ)*rate δ u N := by
  rw [phaseTime,price_eq (i:=20) _ (by norm_num)]
  rfl

theorem cut_eq (u k : ℕ) :
    (↑(k*u^8):ℝ) ≤ k*(↑(u^12):ℝ)^((2:ℝ)/3) := by
  rw [price_eq (i:=8) _ (by norm_num),Nat.cast_mul]

theorem price_low (hp : 0 < u) (hn : 0 < N) (h : 0 ≤ δ) {n : ℕ} (p : 0 < n) :
    1 ≤ (n:ℝ)*rate δ u N :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast p)
    ((show (1:ℝ) ≤ N by exact_mod_cast hn).trans (multiplier_ge (by positivity) h N))

theorem conditional [DecidableEq F] {X Y : Type} {x : I → X} {T U : I → ℝ}
    {p : I → Prop} [DecidablePred p] {y z : I → Y}
    (h : Budget T) (l : Budget U)
    (g : Paid F x (fun i => decide (p i)) (fun i => if p i then T i else U i))
    (a : Paid F x y T) (b : Paid F x z U) :
    Paid F x (fun i => if p i then y i else z i) (fun i => if p i then T i else U i) := by
  apply Paid.test (p:=p) (fun i => by split; exact h i; exact l i) g
  · apply (a.pull Subtype.val).congr (fun i => (ite_eq_left i.property).symm) |>.mono
    intro i
    rw [ite_eq_left i.property]
  · apply (b.pull Subtype.val).congr (fun i => (ite_eq_right i.property).symm) |>.mono
    intro i
    rw [ite_eq_right i.property]

end NR53.Interval
