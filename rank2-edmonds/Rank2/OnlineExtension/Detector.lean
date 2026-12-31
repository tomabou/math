import Rank2.OnlineExtension.Contract
import Rank2.UniformExtension.Detect

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace Rank2.OnlineExtension
open Online Assembly Extension Compress Polynomial
variable {d m n p C c a b t u v w l r h j G k i : ℕ}
    {K : Type} {X Y Z : ℝ} {δ ε : ℝ} {P Q H : ℕ[X]}
    {q s : Pass d m} {f : Inspect m} {full : Bool}

open UniformExtension (Base detect saved_val detect_current detect_small large_char small_char)
variable [Field K] [DecidableEq K]

/-- Reserve the entire alphabet once, record each newly produced
residue and test the first positive zero. The operation counts include
the integer counters, control transfers and vector writes. -/
def scan (h : K → ℕ) (N : ℕ) : (d : ℕ) → Run (Base K d)
  | 0 => ⟨⟨0,Vector.emptyWithCapacity N,0⟩,N+24,max (h 0) (h 1)⟩
  | d+1 =>
    let r := scan h N d
    let a := r.val
    let p := if a.small = 0 ∧ d ≠ 0 ∧ a.current = 0 then d else a.small
    let x := a.current+1
    ⟨⟨x,a.saved.push a.current,p⟩,r.work+48,max r.peak (h x)⟩

theorem scan_val (h : K → ℕ) (N d : ℕ) : (scan h N d).val = (detect K d).val := by
  induction d with
  | zero =>
    have ht : (Vector.emptyWithCapacity N : Vector K 0) = #v[] := by ext i hi;omega
    simp only [scan,detect,ht]
  | succ d ih => simp only [scan,detect,ih]

theorem scan_work (h : K → ℕ) (N d : ℕ) : (scan h N d).work = N+24+d*48 := by
  induction d with
  | zero => simp [scan]
  | succ d ih => simp only [scan,ih,Nat.succ_mul,Nat.add_assoc]

theorem scan_same (h g : K → ℕ) (d : ℕ) : Same (scan h d d) (scan g d d) :=
  ⟨by rw [scan_val,scan_val],by rw [scan_work,scan_work]⟩

theorem increment_height (g : Gauge K) (hi : i ≤ d) : height g (i:K) ≤ alphaH d := by
  have h := Extension.binary_computes (A:=Scalar) (0:K) g
    (hi.trans_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) d))
  exact h.2.height_le

theorem scan_peak (g : Gauge K) (N d : ℕ) (hd : d ≤ N) :
    (scan (height g) N d).peak ≤ alphaH N := by
  induction d with
  | zero =>
    simp only [scan]
    apply max_le
    · exact (height_zero g).trans (by unfold alphaH;omega)
    · exact (height_one g).trans (by unfold alphaH;omega)
  | succ d ih =>
    rw [scan]
    simp only [scan_val,detect_current]
    exact max_le (ih (by omega)) (by simpa [Nat.cast_succ] using increment_height g hd)

theorem scan_values (g : Gauge K) (i : Fin d) :
    height g ((scan (height g) d d).val.saved.get i) ≤ alphaH d := by
  rw [scan_val,saved_val]
  exact increment_height g i.isLt.le

theorem scan_small (h : K → ℕ) (hp : (scan h d d).val.small ≠ 0) :
    let p := (scan h d d).val.small
    p < d ∧ p.Prime ∧ CharP K p := by
  rw [scan_val] at hp ⊢
  exact small_char hp

theorem scan_large (h : K → ℕ) (hp : (scan h d d).val.small = 0) :
    Function.Injective ((scan h d d).val.saved.get) := by
  rw [scan_val] at hp ⊢
  exact large_char hp

theorem no_overflow (h : K → ℕ) (hd : ringChar K = 0 ∨ d ≤ ringChar K) :
    (scan h d d).val.small = 0 := by
  rw [scan_val,detect_small,ite_eq_right]
  omega

end Rank2.OnlineExtension
