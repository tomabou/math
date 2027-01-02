import NR53.Binary
import NR53.OneRow
import NR53.JoinRows

/-! Recursion tree for elimination of a height 2^d by t array. -/
set_option autoImplicit false
namespace NR53.Elim
variable {F : Type} [Field F] [DecidableEq F] {s : ℝ}

structure Instance (F : Type) where
  d : ℕ
  w : ℕ
  t : ℕ
  X : Grid F
  hw : w ≤ t
  fit : 2^d ≤ t

namespace Instance
variable (x : Instance F)

def n := 2^x.d
def half := 2^(x.d-1)
def arg : Args F := ((x.n,x.w,x.t),x.X)
def val := solve x.w x.t x.d x.X
noncomputable def time (s : ℝ) := wideTime s x.n x.t

section
omit [Field F] [DecidableEq F]

theorem pos : 0 < x.n := pow_pos (by decide) _
theorem hpos : 0 < x.half := pow_pos (by decide) _

theorem half_le : x.half ≤ x.n :=
  Nat.pow_le_pow_right (by decide) (Nat.sub_le x.d 1)

theorem twice (h : 0 < x.d) : x.n = x.half+x.half := by
  unfold n half
  conv_lhs => rw [← Nat.sub_add_cancel h,pow_succ,Nat.mul_two]

theorem half_eq (h : 0 < x.d) : x.n/2 = x.half := by
  rw [x.twice h]
  omega

def sub (X : Grid F) : Instance F :=
  ⟨x.d-1,x.w,x.t,X,x.hw,x.half_le.trans x.fit⟩

def left := x.sub x.X
end

def right := x.sub (reduce x.half x.w x.t (lower x.half x.t x.X) x.left.val)

theorem at_zero (h : x.d = 0) : x.val = oneRow x.w x.t x.X := by
  simp only [val,h,solve]

theorem at_node (h : 0 < x.d) :
    x.val = unite x.half x.w x.t x.left.val x.right.val := by
  unfold val
  conv_lhs => rw [← Nat.sub_add_cancel h,solve]
  rfl

noncomputable def tree (F : Type) [Field F] [DecidableEq F] (s : ℝ) :
    Fork (Instance F) (Args F) (Table F) :=
  ⟨Instance.d,arg,val,fun y => y.time s,left,right⟩

theorem ratio (hs : 2 < s) : (2:ℝ)/2^(s-1) < 1 := by
  rw [div_lt_one (by positivity)]
  simpa using Real.rpow_lt_rpow_of_exponent_lt
    (by norm_num : (1:ℝ) < 2) (by linarith : (1:ℝ) < s-1)

theorem split (s : ℝ) (h : 0 < x.d) :
    x.left.time s + x.right.time s ≤ (2:ℝ)/2^(s-1)*x.time s := by
  change wideTime s x.half x.t + wideTime s x.half x.t ≤ _ * wideTime s x.n x.t
  rw [x.twice h,← two_mul]
  unfold wideTime
  push_cast
  rw [← two_mul,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
  have hn : (2:ℝ)^(s-1) ≠ 0 := by positivity
  exact le_of_eq (by field_simp)

def halve (a : Args F) : Args F := ((a.1.1/2,a.1.2),a.2)

theorem fixed_halve : Fixed F (halve (F := F)) := by
  have v := Fixed.var (F := F) (X := Args F)
  exact ((v.fst.fst.quot (.num 2)).pair v.fst.snd).pair v.snd

omit [Field F] [DecidableEq F] in
theorem halve_eq (h : 0 < x.d) : halve x.arg = x.left.arg := by
  simp only [arg,halve,x.half_eq h]
  rfl

end Instance
end NR53.Elim
