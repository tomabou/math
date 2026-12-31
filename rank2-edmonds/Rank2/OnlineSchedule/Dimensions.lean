import Rank2.OnlineFast.Schedule
import Rank2.OnlineSchedule.Boost
import Rank2.UniformMM.Request

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineSchedule
open Online Online.Ordinal
open Forest Forest.Stripe MM OnlineRect OAI.LinearAlgebra.MatrixExponent
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


/-- Tokens for the two widths. Their denominator is 100 throughout. -/
structure Pair (β x : ℝ) where
  row : ℕ
  col : ℕ
  hr : row ≤ 100
  hc : col ≤ 100
  left : (row:ℝ)/100 = β
  right : (col:ℝ)/100 = x

def small : Pair (1/2) 0 := ⟨50,0,by decide,by decide,by norm_num,by norm_num⟩
def mid : Pair (41/50) (17/25) := ⟨82,68,by decide,by decide,by norm_num,by norm_num⟩
def tall : Pair (91/100) (18/25) := ⟨91,72,by decide,by decide,by norm_num,by norm_num⟩

def multiply (n : ℕ) : ℕ → Run ℕ
  | 0 => .step 1 4
  | i+1 =>
    let u := multiply n i
    .step (u.val*n) (u.work+8)

theorem multiplied (n a : ℕ) : multiply n a = .step (n^a) (4+8*a) := by
  induction a with
  | zero => rw [multiply,pow_zero,mul_zero,add_zero]
  | succ i ih =>
    rw [multiply,ih,pow_succ,Nat.mul_succ,← add_assoc]
    rfl

/-- Integer bisection, using one round per bit of initial
interval length. The largest integer in a power is at most n^100. -/
def search (q : ℕ) : ℕ → ℕ → ℕ → Run ℕ
  | 0,l,_ => .step l 8
  | r+1,l,h =>
    if l < h then
      let j := (l+h)/2
      let p := multiply j 100
      let s := if q ≤ p.val then search q r l j else search q r (j+1) h
      .step s.val (p.work+s.work+40)
    else .step l 16

theorem searched {l h z : ℕ} (hl : l ≤ z) (hh : z ≤ h) (hr : h < l+2^k)
    (hz : ∀ j : ℕ, n ≤ j^100 ↔ z ≤ j) :
    (search n k l h).val = z ∧ (search n k l h).work ≤ 16+1024*k ∧
    (search n k l h).peak = 0 := by
  induction k generalizing l h with
  | zero => simp only [search,Run.step,and_true];omega
  | succ k ih =>
    rw [pow_succ] at hr
    rw [search]
    split
    · simp only [multiplied,Run.step,hz]
      split
      · have ht := ih (l:=l) (h:=(l+h)/2) hl (by omega) (by omega)
        exact ⟨ht.1,by omega,trivial⟩
      · have ht := ih (l:=(l+h)/2+1) (h:=h) (by omega) hh (by omega)
        exact ⟨ht.1,by omega,trivial⟩
    simp only [Run.step,and_true];omega


open OnlineFast

theorem climb_exact (n k x : ℕ) : (climb 2 n k x).work =
    16*(climb 2 n k x).val.1+8 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [climb]
    split
    · rfl
    dsimp only
    have := ih (2*x)
    omega

def sizeAt (n a : ℕ) : Run ℕ :=
  let t := OnlineFast.schedule 2 n
  let v := multiply n a
  let u := search v.val t.val.1 0 n
  .step u.val (t.work+u.work+v.work+24)

theorem size_ok {x : ℝ} (hn : 0 < n) (ha : a ≤ 100) (hx : (a:ℝ)/100=x) :
    (sizeAt n a).val = side n x ∧ (sizeAt n a).work ≤ 2048*limit n ∧
    (sizeAt n a).peak = 0 := by
  have hs : x ≤ 1 := by
    rw [← hx,div_le_iff₀ (by norm_num),one_mul];exact_mod_cast ha
  have hh : side n x ≤ n := by simpa using side_mono hn hs
  have he : ∀ j : ℕ, n^a ≤ j^100 ↔ side n x ≤ j := by
    intro j
    simpa only [Nat.cast_ofNat,hx] using
      (UniformMM.Request.side_iff a n j 100 (by decide)).symm
  have ht : (OnlineFast.schedule 2 n).val.1 = Nat.log 2 n+1 := depth_eq (by decide) hn
  have hi : n < 0+2^(OnlineFast.schedule 2 n).val.1 := by
    rw [ht,zero_add];exact Nat.lt_pow_succ_log_self (by decide) _
  have hu := searched (Nat.zero_le _) hh hi he
  have hw : (OnlineFast.schedule 2 n).work =
      16*(OnlineFast.schedule 2 n).val.1+8 := climb_exact n n 1
  simp only [sizeAt,multiplied,Run.step]
  exact ⟨hu.1,by unfold limit;omega,trivial⟩

def sizes {β x : ℝ} (v : Pair β x) (m : ℕ) : Run (ℕ × ℕ) :=
  let y := sizeAt (width m) v.row
  let z := sizeAt (width m) v.col
  .step (y.val,z.val) (y.work+z.work+256)

theorem sizes_ok {β x : ℝ} (v : Pair β x) (m : ℕ) :
    (sizes v m).val = (side (width m) β,side (width m) x) ∧
    (sizes v m).work+16 ≤ 8192*limit (width m) ∧ (sizes v m).peak = 0 := by
  have hy := size_ok (Tariffs.pos m) v.hr v.left
  have hz := size_ok (Tariffs.pos m) v.hc v.right
  simp only [sizes,Run.step,hy.1,hz.1]
  have : 2 ≤ limit (width m) := by unfold limit;omega
  exact ⟨trivial,by omega,trivial⟩

end Rank2.OnlineSchedule

