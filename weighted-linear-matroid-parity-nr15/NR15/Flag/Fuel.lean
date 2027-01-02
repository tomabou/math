import NR15.Flag.Brief

/-! A dimension-only loop bound. The extra parameter E measures the
square of the initial live cutoff relative to h. It is permitted to
depend on the dimensions but is never passed to the program. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Station
open NR53 NR53.Branched
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ} {I : Type*}
  {T : I → Digit.Stage F} {X : I → Digit.Frame F}
  {H N B E : I → ℕ} {t : Digit.Stage F} {h n b : ℕ}

def allowance (δ : ℝ) (t : Digit.Stage F) (h n e : ℕ) :=
  rate δ h n ((e+2)*fuel t h)

theorem Shape.fuel (z : Shape t h n b) (e : ℕ) :
    b ≤ (e+2)*fuel t h :=
  z.tight.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 50000)).trans
    ((Nat.le_mul_of_pos_right _ (logFactor_pos t.rows)).trans
      ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega : 0 < e+2)))))

theorem Shape.log_le (z : Shape t h n b) (d : 0 < δ) (e : ℕ) :
    (logFactor t.rows:ℝ) ≤ allowance δ t h n e := by
  refine le_trans (Nat.cast_le.mpr ?_) (z.room d (z.solid.trans_le (z.fuel e)))
  have k := z.span
  have p := t.bounds.2.1
  have y := z.rank
  exact (Front.Pulse.log_linear _).trans
    ((show t.rows+1 ≤ 40*(h*h) by omega).trans
      (Nat.le_mul_of_pos_right _ (by omega)))

local notation "A" => (fun i => allowance δ (T i) (H i) (N i) (E i))
local notation "P" => (fun i => source (T i) (X i) (H i))

variable (d : 0 < δ) (z : ∀ i, Shape (T i) (H i) (N i) (B i))
include d z
theorem budget : Budget A := rate_budget d z (fun i => (z i).fuel (E i))

theorem paid_fuel :
    Paid F P (fun i => fuel (T i) (H i)) A := by
  have y := Paid.input (F:=F) (a:=P) (T:=A)
  have w := budget (E:=E) d z
  have c := (y.fst.fst.fst.fst.fst.thenFixed Fixed.var.asInt w).seq
    (paid_log F (fun i => (T i).rows) w (fun i => (z i).log_le d (E i)))
  exact (y.snd.pair c).thenFixed
    (show Fixed F (fun x : ℕ × ℕ => 50000*x.1*x.2+1) by circuit) w

end NR15.Flag.Station
