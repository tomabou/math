import NR15.Tier.ShiftStage
import NR15.Run.Compile

/-! Scalar implementation of the auxiliary signed-digit table. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Shift.Task
open NR53 NR53.Phase Finset Digit
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ} {d : ℕ} (z : Task F)

def per (σ : ℝ) (d : ℕ) := rate σ d z.x.rows z.x.pairs
def all (σ : ℝ) (d : ℕ) := (z.length:ℝ)*z.per σ d
def delay (k : ℕ) := lag k z.x.rows z.x.pairs
def record := (z.length,z.frame 1,z.base,z.initial)

theorem length_pos : 0 < z.length := Nat.succ_pos _

theorem length_bound : z.length ≤ 3 * logFactor (z.x.pairs+z.x.rows) := by
  have a := logFactor_mono (Nat.le_add_left z.x.rows z.x.pairs)
  have b := logFactor_pos (z.x.pairs+z.x.rows)
  unfold length
  omega

theorem covers (p : 0 ≤ σ) (d : ℕ) : (z.x.pairs:ℝ) ≤ z.per σ d := by
  have u := Real.one_le_rpow (show (1:ℝ) ≤ z.x.rows by exact_mod_cast z.pos) p
  have v := one_le_pow₀ (show (1:ℝ) ≤ logFactor (z.x.pairs+z.x.rows)
    by exact_mod_cast logFactor_pos _) (n:=d)
  exact (le_mul_of_one_le_left (by positivity) u).trans
    (le_mul_of_one_le_right (by positivity) v)

theorem unit_budget (p : 0 ≤ σ) (d : ℕ) :
    Budget (fun z : Task F => z.per σ d) :=
  (Budget.of_nat pos_pairs).grow fun i => i.covers p d

theorem budget (p : 0 ≤ σ) (d : ℕ) : Budget (fun z : Task F => z.all σ d) :=
  (Budget.of_nat length_pos).mul (unit_budget p d)

theorem small (p : 0 ≤ σ) (d : ℕ) : z.per σ d ≤ z.all σ d :=
  le_mul_of_one_le_left ((unit_budget p d).nonneg z) ((Budget.of_nat length_pos) z)

theorem pay_length (p : 0 ≤ σ) :
    Paid F (input (F:=F)) length (fun z => z.all σ d) := by
  have b := budget (F:=F) p d
  have a := (Fixed.var (X:=Input F × Carry F) (F:=F)).fst.fst.fst.scale (.int 1)
  have x := (a.congr (g:=fun y => (y.1.rows:ℤ)) (by intro i; exact mul_one _)).paid input b
  have h := paid_log F (fun i : Task F => i.x.rows) b (by
    intro i
    exact (Nat.cast_le.mpr (show logFactor i.x.rows ≤ i.length by unfold length; omega)).trans
      (le_mul_of_one_le_right (by positivity) (unit_budget p d i)))
  exact (x.seq h).thenFixed (Fixed.var.inc (.num 2)) b

abbrev Argu (F : Type) := (Input F × Carry F) × ℕ

theorem pay_base (p : 0 ≤ σ) :
    Paid F (input (F:=F)) base (fun z => z.all σ d) := by
  have b := budget (F:=F) p d
  have x := Fixed.var (F:=F) (X:=Input F × Carry F)
  have a : Fixed F (fun y : Argu F => (2*(y.1.1.rows+1):ℕ)) := by circuit
  have v := (a.scale (b:=fun y => y.1.1.2.2 y.2) (by circuit)).minus (.int 1)
  exact (x.fst.fst.paid input b).pair
    ((x.fst.snd.fst.paid input b).pair (Fixed.payTab x.fst.fst.snd (.int 0) v input b
      (fun i => (i.covers p d).trans (i.small p d))))

theorem pay_first (p : 0 ≤ σ) :
    Paid F (input (F:=F)) (fun z => z.frame 1) (fun z => z.all σ d) := by
  have b := budget (F:=F) p d
  have x := Fixed.var (F:=F) (X:=Input F × Carry F)
  have a : Fixed F (fun y : Argu F => factor y.1.1.rows) := by circuit
  have v := (a.scale (b:=fun y => y.1.1.2.2 y.2) (by circuit)).plus
    ((Fixed.var (X:=Argu F)).fst.snd.fst.get Fixed.var.snd |>.branch (.int 1) (.int (-1)))
  have t := Fixed.payTab x.fst.fst.snd (.int 0) v input b
    (fun i => (i.covers p d).trans (i.small p d))
  apply (x.fst.fst.paid input b).pair
  apply (x.fst.snd.fst.paid input b).pair
  exact t.congr (by intro i; simp [adjusted,Input.pairs])

theorem wide (p : 0 ≤ σ) (d : ℕ) : Budget (fun i : Task F => 24*i.all σ d) :=
  (budget p d).grow fun i => by linarith [budget p d i]

theorem bounds (p : 0 ≤ σ) (d : ℕ) :
    (↑(z.x.rows + extra z.a + extra z.a):ℝ) ≤ 24 * z.all σ d ∧
      (z.a.2.2.2.1:ℝ) ≤ 24 * z.all σ d := by
  have a := z.stamp.basis.2
  have b := Finset.card_le_univ (z.x.decode z.a.1)
  rw [Fintype.card_fin] at b
  have h := z.stamp.rows
  have l := z.compact.height z.pos
  rw [z.cuts] at l
  have u : (↑(24*z.x.pairs):ℝ) ≤ 24*z.all σ d := by
    push_cast
    exact mul_le_mul_of_nonneg_left ((z.covers p d).trans (z.small p d)) (by norm_num)
  constructor <;> refine le_trans ?_ u <;> exact_mod_cast (by omega : _ ≤ 24*z.x.pairs)

theorem pay_initial (p : 0 ≤ σ) :
    Paid F (input (F:=F)) initial (fun z => z.all σ d) := by
  have b := wide (F:=F) p d
  have x := Fixed.var (F:=F) (X:=Input F × Carry F)
  have a : Fixed F (fun y : Argu F => scale y.1.1.rows) := by circuit
  have v := (a.scale (b:=fun y => y.1.2.2.2.2.2.1 y.2) (by circuit)).plus
    (b:=fun y => delta (y.1.1.rows + extra y.1.2) y.2) (by circuit)
  have t := Fixed.payTab (n:=fun y : Input F × Carry F => y.1.rows+extra y.2+extra y.2)
    (by circuit) (.int 0) v input b (fun i => (i.bounds p d).1)
  have w := Fixed.payTab x.snd.snd.snd.snd.fst (.num 0)
    (f:=fun y : Argu F => scale y.1.1.rows * y.1.2.2.2.2.2.2.2 y.2)
    (by circuit) input b (fun i => (i.bounds p d).2)
  have y := x.snd.paid input b
  apply Paid.grow (T:=fun z => 24*z.all σ d) _ 24 (by intro i; norm_num)
  exact y.fst.pair ((((Fixed.bit false).empty).paid input b).pair (y.snd.snd.fst.pair
    (y.snd.snd.snd.fst.pair (t.pair (y.snd.snd.snd.snd.snd.fst.pair w)))))

theorem pay_record (p : 0 ≤ σ) :
    Paid F (input (F:=F)) record (fun z => z.all σ d) :=
  (pay_length p).pair ((pay_first p).pair ((pay_base p).pair (pay_initial p)))

end NR15.Tier.Shift.Task
