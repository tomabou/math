import NR15.Tier.NodeCost
import NR53.Binary

/-!
A uniform program for the full timeline. The number of occupied queries
can be smaller than the horizon. There is no search for a nonempty side.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Stream
open NR53
variable {F : Type} [Field F]

structure Interval (F : Type) [Field F] where
  x : Board F
  valid : x.Valid
  d : ℕ
  len : x.t = 2^d

def side (t : ℕ) := 32*t
def charge (t : ℕ) := (side t:ℝ)^exponent

theorem room {I : Type*} {m : I → ℕ} (pos : ∀ i, 0 < m i) :
    Room m (fun i => (m i:ℝ)^exponent) where
  pos := pos
  area i := by
    rw [← sq,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (Budget.of_nat pos i) (by unfold exponent; norm_num)
  speed _ := le_rfl

namespace Interval
variable (s : Interval F)

theorem pos : 0 < s.x.t := by rw [s.len]; positivity

theorem half (h : 0 < s.d) : s.x.t / 2 = 2^(s.d-1) := by
  rw [s.len,show s.d = s.d-1+1 from by omega,pow_succ,Nat.mul_div_cancel _ (by decide)]
  simp

theorem two (h : 0 < s.d) : s.x.t = s.x.t/2 + s.x.t/2 := by
  rw [s.half h,s.len]
  nth_rw 1 [show s.d = s.d-1+1 from by omega]
  rw [pow_succ,mul_two]

theorem fit {I : Type*} (s : I → Interval F) :
    Fit (fun i => (s i).x) (fun i => side (s i).x.t) (fun i => charge (s i).x.t) where
  toRoom := room (fun i => Nat.mul_pos (by decide) (s i).pos)
  valid i := (s i).valid
  size i := by
    have := (s i).valid.size
    have := (s i).pos
    unfold side
    omega

variable [DecidableEq F]

def left : Interval F :=
  if h : 0 < s.d then
    ⟨s.x.slice 0 (s.x.t/2), s.valid.half (by omega) (s.two h),s.d-1,s.half h⟩
  else s

def right : Interval F :=
  if h : 0 < s.d then
    ⟨s.x.slice (s.x.t/2) (s.x.t/2), s.valid.half (s.two h).ge (s.two h),s.d-1,s.half h⟩
  else s

def fork (F : Type) [Field F] [DecidableEq F] : Fork (Interval F) (Raw F) (Grid F) where
  depth s := s.d
  arg s := s.x.raw
  val s := Board.run s.d s.x
  bill s := charge s.x.t
  left s := s.left
  right s := s.right

theorem down (h : 0 < s.d) : s.left.d + 1 = s.d ∧ s.right.d + 1 = s.d := by
  simp only [left,right,dite_eq_left h]
  omega

theorem sum (h : 0 < s.d) :
    charge s.left.x.t + charge s.right.x.t ≤ 1/2 * charge s.x.t := by
  simp only [left,right,dite_eq_left h]
  have e : (side s.x.t : ℝ) = 2 * (side (s.x.t/2) : ℝ) := by
    exact_mod_cast (show side s.x.t = 2 * side (s.x.t/2) by
      unfold side
      have := s.two h
      omega)
  have a : (4:ℝ) ≤ 2^exponent := by
    have p := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show (2:ℝ) ≤ exponent by unfold exponent; norm_num)
    norm_num at p
    exact p
  unfold charge
  rw [e,Real.mul_rpow (by norm_num) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right a (by positivity :
    (0:ℝ) ≤ (side (s.x.t/2):ℝ)^exponent)]

theorem output (h : 0 < s.d) :
    s.x.join (Board.run s.left.d s.left.x) (Board.run s.right.d s.right.x) =
      Board.run s.d s.x := by
  simp only [left,right,dite_eq_left h]
  conv => rhs; arg 1; rw [show s.d = s.d-1+1 from by omega]
  rfl

theorem paid :
    Paid F (fun s : Interval F => (s.x.raw,s.d))
      (fun s => Board.run s.d s.x) (fun s => charge s.x.t) := by
  let L := fit (fun i : (fork F).Tip => i.val)
  let M := fit (fun i : (fork F).Node => i.val)
  apply (fork F).implement (θ := 1/2) (by norm_num) (fit (id : Interval F → Interval F)).budget
    (((Fixed.lit (0:F)).empty).empty) (fun i => i.down) (fun i => i.sum)
  · exact L.single.congr (fun i => by
      change i.val.x.single = Board.run i.val.d i.val.x
      rw [show i.val.d = 0 from i.property]
      rfl)
  · exact M.left.congr (fun i => by
      change _ = i.val.left.x.raw
      rw [left,dite_eq_left (show 0 < i.val.d from i.property)])
  · apply Paid.input.fst.seq
    exact M.right.congr (fun i => by
      change _ = i.val.right.x.raw
      rw [right,dite_eq_left (show 0 < i.val.d from i.property)])
  · exact (M.join _ _).congr (fun i => i.val.output i.property)

end Interval
end NR15.Tier.Stream
