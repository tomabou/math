import NR15.Tier.EaSlender
import NR15.Tier.DbScan
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid
open Finset NR53.Recovery.Upper Substitute
variable {I H : Type} [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H]
  {S Y : H → Finset I} {M : Finset I} {x y : H}
  {F : Type} [Field F] {s δ : ℝ} {l r : Pool F} {w : Force.Heavy F}
  {a c d m N : ℕ} {z : Region}

/-- Round the area of a single strip pair up to a number of full
ambient rows. This numerical count never occurs in the program. -/
def lanes (a c d N : ℕ) := areaAt a c d N / N + 1

theorem lanes_pos (a c d N : ℕ) : 0 < lanes a c d N := Nat.succ_pos _

theorem at_le (b : Box a c d m N) : areaAt a c d N ≤ lanes a c d N * N := by
  have p := Nat.mod_lt (areaAt a c d N) (b.one.trans_le b.le)
  have q := Nat.mod_add_div (areaAt a c d N) N
  unfold lanes
  rw [add_mul,one_mul,mul_comm (areaAt a c d N / N)]
  omega

theorem at_ge (_b : Box a c d m N) : lanes a c d N * N ≤ 2 * areaAt a c d N := by
  have l := Nat.div_mul_le_self (areaAt a c d N) N
  have h : N ≤ areaAt a c d N :=
    (Nat.le_mul_of_pos_left N (Nat.succ_pos c)).trans (Nat.le_add_left _ _)
  unfold lanes
  rw [add_mul,one_mul]
  omega

theorem lanes_le (b : Box a c d m N) : lanes a c d N ≤ 64*N := by
  apply Nat.le_of_mul_le_mul_right _ (b.one.trans_le b.le)
  refine (at_ge b).trans ?_
  unfold areaAt
  nlinarith [Nat.mul_le_mul (b.rows.trans b.le) b.rest,
    Nat.mul_le_mul_right N (b.light.trans b.le)]

theorem light_le (b : Box a c d m N) : c+1 ≤ lanes a c d N := by
  apply Nat.le_of_mul_le_mul_right _ (b.one.trans_le b.le)
  exact (Nat.le_add_left _ _).trans (at_le b)

theorem slender (b : Box a c d m N) (h : Sides a c d N l r) :
    Slender (lanes a c d N) (64*N) l r := by
  obtain ⟨-,p,q,e⟩ := h.bounds b
  have v := b.le
  refine ⟨lanes_pos ..,lanes_le b,h.same,e.trans (Nat.mul_le_mul_left _ (light_le b)),
    by omega,?_,by omega⟩
  exact (h.area b).trans (by nlinarith [at_le b])

theorem volume (b : Box a c d m N) (u : Prefix a c d N w) :
    NR15.Strip.total w ≤ 43*areaAt a c d N * logFactor (640*(64*N)) := by
  have g := u.rows
  have e := u.tail
  have t := u.bounds b
  have h := (u.heavy.trans b.rows).trans b.le
  have l : w.space ≤ 43*areaAt a c d N := by
    rw [Force.Heavy.space_eq]
    have q : w.a*w.c ≤ 3*areaAt a c d N := by
      apply (Nat.mul_le_mul h (by omega : w.c ≤ 3*(c+1))).trans
      unfold areaAt
      nlinarith [Nat.zero_le (a*d)]
    have := u.area b
    omega
  exact Nat.mul_le_mul l (logFactor_mono (by omega))

def localTime (s : ℝ) (z : Region) (u : ℕ) :=
  Upper.own s (lanes z.a z.c z.d z.N) (64*z.N) u

theorem allowance (s : ℝ) (z : Region) (u : ℕ) :
    136 * ((lanes z.a z.c z.d z.N:ℝ) * ((64*z.N:ℕ):ℝ) * logFactor (640*(64*z.N))) ≤
      localTime s z u :=
  mul_le_mul (factor_low s)
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (excess_nn ..)))
    (by positivity) ((show (0:ℝ) ≤ 136 by norm_num).trans (factor_low s))

theorem pass (s : ℝ) (u : ℕ) (p : Prefix z.a z.c z.d z.N w) :
    NR15.Strip.charge w ≤ localTime s z u := by
  apply le_trans _ (allowance s z u)
  unfold NR15.Strip.charge
  rw [← Nat.cast_mul, ← Nat.cast_mul, show (136:ℝ) = ↑(136:ℕ) by rfl, ← Nat.cast_mul, Nat.cast_le]
  refine (Nat.mul_le_mul_left 111 (volume z.shape p)).trans ?_
  rw [← mul_assoc 111,← mul_assoc 136]
  apply Nat.mul_le_mul_right
  nlinarith [at_le z.shape]

theorem local_budget (s : ℝ) (z : Region) (u : ℕ) : 1 ≤ localTime s z u :=
  budget _ _ (lanes_pos ..) (lanes_le z.shape)

theorem local_cap (s : ℝ) (z : Region) (u : ℕ) :
    16*(areaAt z.a z.c z.d z.N:ℝ) ≤ localTime s z u := by
  apply le_trans _ (room s (lanes z.a z.c z.d z.N) (64*z.N) u)
  norm_cast
  nlinarith [at_le z.shape]

theorem global_cap (s : ℝ) (z : Region) (u : ℕ) :
    (z.N:ℝ) ≤ localTime s z u := by
  have h : z.N ≤ areaAt z.a z.c z.d z.N :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_left _ _)
  apply le_trans _ (local_cap s z u)
  norm_cast
  omega

end NR53.Recovery.Mid

