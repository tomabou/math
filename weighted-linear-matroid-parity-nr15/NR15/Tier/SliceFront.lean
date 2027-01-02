import NR15.Tier.WirePay
/-! Before selection every component shares only the directory
and the unsolved rectangles. This part takes linear work in the
black by total board size, up to the directory search factor. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Wire.Reader
open NR53 NR53.Phys NR53.Skew Classical Matrix Finset NR53.Front
open NR53.Phys.Bands NR53.Phys.Bands.Level
open NR53.Phys.Bands.Level.Print (search search_pos)
variable {F : Type} [Field F] [DecidableEq F] {x : Cabinet F} {n : ℕ}


def intake (x : Cabinet F) :=
  (bound x:ℝ) * (↑(bound x + width x : ℕ):ℝ) * search x

def shell (x : Cabinet F) : Image F := (Print.file x,pointers (Print.file x),0,0)
def rectangles (x : Cabinet F) := (prepare (Print.file x)).2

theorem lookup_le (x : Cabinet F) : rate x ≤ intake x := by
  unfold rate workRate
  rw [mul_left_comm,mul_comm (logFactor _ : ℝ)]
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (search_pos _))
  have a : capacity x ≤ bound x := by unfold capacity bound;omega
  have b : scanRate x ≤ (↑(bound x + width x : ℕ):ℝ) := by
    unfold scanRate bound
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) (count x)]
  exact mul_le_mul (Nat.cast_le.mpr a) b (zero_le_one.trans (scan_ge _)) (by positivity)

theorem read_le (p : Sound n x) : time (Print.file x) ≤ intake x := by
  unfold time line
  rw [← mul_assoc]
  have d := tall_le p
  have e : long (Print.file x) ≤ bound x + width x := Nat.add_le_add_right d _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (Nat.cast_le.mpr d) (Nat.cast_le.mpr e) (by positivity) (by positivity))
    (zero_le_one.trans (search_pos _))

theorem width_intake (x : Cabinet F) : (↑(width x+1:ℕ):ℝ) ≤ intake x := by
  have a : 1 ≤ bound x := by unfold bound;omega
  exact (Nat.cast_le.mpr (show width x+1 ≤ bound x+width x by omega)).trans
    ((le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.mpr a)).trans
      (le_mul_of_one_le_right (by positivity) (search_pos x)))

theorem budget_intake : Budget (intake (F:=F)) :=
  fun x => (Nat.one_le_cast.mpr (Nat.succ_pos _)).trans (width_intake x)

theorem clean_intake : Paid F (@id (Cabinet F)) clean intake := by
  have a := Fixed.var (F:=F) (X:=Cabinet F)
  have r := Fixed.var (F:=F) (X:=Cabinet F × ℕ)
  have q := r.fst.snd.get r.snd
  have v : Fixed F (fun z : Cabinet F × ℕ => prune (z.1.2 z.2)) :=
    Fixed.by_test (q.snd.fst.eq (.num 0))
      (q.fst.pair (q.snd.fst.pair blank_cost.snd.snd)) q
  exact (a.fst.paid id budget_intake).pair
    (Fixed.payTab (fixed_width a) blank_cost v id budget_intake
      (fun x => (Nat.cast_le.mpr (Nat.le_succ _)).trans (width_intake x)))

theorem intake_clean (x : Cabinet F) : intake (clean x) = intake x := by
  have e : heightSum (clean x) = heightSum x := by
    unfold heightSum totalN
    apply sum_congr rfl
    intro i _
    exact (piles_same (x:=x) rfl i).height.symm
  unfold intake search
  rw [e]
  rfl

theorem deskfront {I : Type*} (p : I → Cabinet F) (n : I → ℕ)
    (v : ∀ i, Sound (n i) (clean (p i))) :
    Paid F p (fun i => (shell (clean (p i)),rectangles (clean (p i))))
      (fun i => intake (clean (p i))) := by
  let q := fun i => clean (p i)
  let f := fun i => Print.file (q i)
  have b : Budget (fun i => intake (q i)) := fun _ => budget_intake _
  have a := (clean_intake.pull p).mono (U:=fun i => intake (q i))
    (fun i => (intake_clean _).symm.le)
  have r := a.seq ((Print.paid_file n q v).mono (fun i => lookup_le _))
  have m := (pay_prepare.pull f).mono (fun i => read_le (v i))
  have d := (pay_pointers.pull f).mono (fun i => read_le (v i))
  have z := ((Fixed.lit (F:=F) 0).empty.empty).paid p b
  exact (r.pair ((r.seq d).pair (z.pair z))).pair (r.seq m).snd

end NR15.Tier.Wire.Reader

