import NR53.AlarmDuelCost
import NR53.AlarmAxes
import NR53.DoubleUntil

/-! Round each opposite width independently. In particular the many-source side has only the smaller number of target leaves. The plan stores both depths and both rounded widths. -/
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
variable {E : ℤ} {Y : Twin (Mem ℤ)} {p₀ : Mem ℤ}

def extra (n : ℕ) : ℕ := logFactor n + 1
def spec (m n : ℕ) : Shape := (m,extra n,2^extra n)
def design (m n : ℕ) (E : ℤ) : Plan := (E,spec m n,spec n m)
def Small (u : Plan) := ∀ b, width u b ≤ 2*(sources u (!b)+2)

theorem right_size : Sized (design m n E) := by intro b;cases b <;> rfl

theorem covered (n : ℕ) : n ≤ 2^extra n :=
  (show n < n+2 by omega).trans (Doubling.outside (n+2)) |>.le

theorem covers_design : Covers (design m n E) := by
  intro b;cases b
  · exact covered _
  · exact covered _

theorem small_design : Small (design m n E) := by
  intro b;cases b
  · exact Doubling.ceiling_le (d:=m+2) (by omega)
  · exact Doubling.ceiling_le (d:=n+2) (by omega)

def overhead (m n : ℕ) := logFactor (2*(m+n)) + 2

theorem overhead_one : 1 ≤ overhead m n := by unfold overhead;omega

theorem overhead_bound (a : k ≤ 2*(m+n)) :
    logFactor k + 2 ≤ overhead m n := by
  unfold overhead logFactor
  exact Nat.add_le_add_right (Nat.log_mono_right (Nat.add_le_add_right a _)) _

theorem fits_design : Fits (design m n E) (overhead m n) := by
  have hp (k) (l : k ≤ m+n) : (extra k:ℝ)+1 ≤ (overhead m n:ℝ) ∧
      (logFactor (2*k):ℝ) ≤ (overhead m n:ℝ) := by
    unfold extra
    constructor
    · exact_mod_cast overhead_bound (k:=k) (by omega)
    · exact_mod_cast (show logFactor (2*k) ≤ overhead m n by
        have := overhead_bound (m:=m) (n:=n) (k:=2*k) (by omega);omega)
  intro b
  cases b
  · exact ⟨(hp m (by omega)).1,(hp n (by omega)).2⟩
  · exact ⟨(hp n (by omega)).1,(hp m (by omega)).2⟩

theorem depth_power : scan 1 (fun _ (a : ℕ) => 2*a) d = 2^d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [scan,ih,pow_succ,mul_comm]

end NR53.Alarm
