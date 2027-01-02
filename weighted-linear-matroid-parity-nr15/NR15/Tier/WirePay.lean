import NR15.Tier.WireRun
import NR53.PrintMemo
import NR53.Charge

/-! The first solve fits in a single global work bound. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Wire.Reader
open NR53 NR53.Phys NR53.Skew Classical Matrix Finset NR53.Front
open NR53.Phys.Bands NR53.Phys.Bands.Level
open NR53.Phys.Bands.Level.Print (search search_pos)
variable {F : Type} [Field F] [DecidableEq F] {x : Cabinet F} {n : ℕ}

def bound (x : Cabinet F) := 6*count x + 4
def bill (x : Cabinet F) := wideTime (5/2) (bound x) (bound x + width x) * search x

theorem limit (x : Cabinet F) :
    (bound x:ℝ) * (↑(bound x + width x : ℕ):ℝ) * search x ≤ bill x := by
  unfold bill
  exact mul_le_mul_of_nonneg_right (wide_cover (by unfold bound; omega) (by norm_num))
    (zero_le_one.trans (search_pos _))

theorem charge (x : Cabinet F) : rate x ≤ bill x := by
  unfold rate workRate
  rw [mul_left_comm,mul_comm (logFactor _ : ℝ)]
  refine le_trans ?_ (limit x)
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (search_pos _))
  have a : capacity x ≤ bound x := by unfold capacity bound;omega
  have b : scanRate x ≤ (↑(bound x + width x : ℕ):ℝ) := by
    unfold scanRate bound
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) (count x)]
  exact mul_le_mul (Nat.cast_le.mpr a) b (zero_le_one.trans (scan_ge _)) (by positivity)

theorem width_bill (x : Cabinet F) : (width x:ℝ) + 1 ≤ bill x := by
  have c : (1:ℝ) ≤ capacity x := by exact_mod_cast (show 1 ≤ capacity x by unfold capacity;omega)
  have r := le_mul_of_one_le_left (zero_le_one.trans ((scan_ge x).trans (work_ge x))) c
  refine le_trans ?_ ((work_ge x).trans (r.trans (charge x)))
  unfold scanRate
  linarith [Nat.cast_nonneg (α:=ℝ) (count x)]

theorem tall_le (p : Sound n x) : tall (Print.file x) ≤ bound x := by
  change count x + ((directory x).1+1)+1 ≤ _
  unfold bound
  have e := (complete p).bound
  omega

theorem time_le (p : Sound n x) : time (Print.file x) ≤ bill x := by
  unfold time line
  rw [← mul_assoc]
  have d := tall_le p
  have e : long (Print.file x) ≤ bound x + width x := Nat.add_le_add_right d _
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (Nat.cast_le.mpr d) (Nat.cast_le.mpr e) (by positivity) (by positivity))
    (zero_le_one.trans (search_pos _))) (limit x)

theorem solve_le (p : Sound n x) :
    GridOp.bill (1/4) (prepare (Print.file x)) ≤ bill x := by
  have d : GridOp.k (prepare (Print.file x)) ≤ bound x :=
    (Nat.le_succ _).trans (tall_le p)
  unfold GridOp.bill
  rw [show (9/4+1/4:ℝ) = 5/2 by norm_num]
  refine le_trans ?_ (le_mul_of_one_le_right (by unfold wideTime; positivity) (search_pos x))
  exact (Elim.wide_mono d (by norm_num : (2:ℝ) ≤ 5/2)).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.add_le_add_right d (width x))) (by positivity))

theorem pay_run {I : Type*} (p : I → Cabinet F) (n : I → ℕ) (v : ∀ i, Sound (n i) (p i)) :
    Paid F p (fun i => run (p i)) (fun i => bill (p i)) := by
  let f := fun i => Print.file (p i)
  have r := (Print.paid_file n p v).mono (fun i => charge _)
  have m := (pay_prepare.pull f).mono (fun i => time_le (v i))
  have d := (pay_pointers.pull f).mono (fun i => time_le (v i))
  have u := GridOp.cost (fun i => prepare (f i)) (fun i => Nat.succ_pos _)
    (by norm_num : (0:ℝ) < 1/4)
  exact r.pair ((r.seq d).pair ((r.seq m).seq (u.mono (fun i => solve_le (v i)))))

theorem equal_bill (x : Cabinet F) : bill (clean x) = bill x := by
  have e : heightSum (clean x) = heightSum x := by
    unfold heightSum totalN
    apply sum_congr rfl
    intro i _
    exact (piles_same (x:=x) rfl i).height.symm
  unfold bill search
  rw [e]
  rfl

theorem roomBill : Budget (bill (F:=F)) := by
  intro x
  exact le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _)) (width_bill x)

theorem pay_clean : Paid F (@id (Cabinet F)) clean bill := by
  have a := Fixed.var (F:=F) (X:=Cabinet F)
  have r := Fixed.var (F:=F) (X:=Cabinet F × ℕ)
  have q := r.fst.snd.get r.snd
  have v : Fixed F (fun z : Cabinet F × ℕ => prune (z.1.2 z.2)) :=
    Fixed.by_test (q.snd.fst.eq (.num 0))
      (q.fst.pair (q.snd.fst.pair blank_cost.snd.snd)) q
  exact (a.fst.paid id roomBill).pair (Fixed.payTab (fixed_width a) blank_cost v id roomBill
    (fun x => le_trans (le_add_of_nonneg_right zero_le_one) (width_bill x)))

theorem paid {I : Type*} (p : I → Cabinet F) (n : I → ℕ) (v : ∀ i, Sound (n i) (clean (p i))) :
    Paid F p (fun i => run (clean (p i))) (fun i => bill (p i)) :=
  (pay_clean.pull p).seq ((pay_run _ n v).mono (fun _ => (equal_bill _).le))

end NR15.Tier.Wire.Reader
