import NR15.SweepScan.Pairs
import NR15.SweepScan.Select
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rake

open NR53 NR53.Front NR15.Scan Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {z : Front.Job F} {K : Mem Bool} {σ w : Mem ℕ}
variable {c : Window} {d : Desk F} {e : Window}

def charge (n m : ℕ) (f : Mem ℕ) := n+1+cross n m f
def fee (x : Front.Data F) := charge x.1.1 x.1.2 x.2.1

theorem bound (g : Sound x) :
    ticket x (choose x (center x.1.1 x.2.1)) ≤ 400*fee x := by
  have p : ∀ i < x.1.2, x.2.1 i < x.1.1 :=
    fun i t => (g.names i (t.trans_le g.valid)).1
  let k := center x.1.1 x.2.1
  have u := Nat.mul_le_mul_left x.1.1 (few x k _ g.valid)
  have v := Nat.mul_le_mul_left x.1.2 (few x k _ le_rfl)
  have w := cells_le (keep x (choose x k)) x.1.1
  have d := cells_le (keep x (choose x k)) x.1.2
  unfold k at u v w d
  unfold ticket effort fee charge
  linarith only [left _ p,right _ p,u,v,w,d,g.valid,
    Nat.zero_le (cross x.1.1 x.1.2 x.2.1)]

def pick (x : Front.Data F) : Draft F :=
  let k := center x.1.1 x.2.1
  (x,k,choose x k)

theorem pay_pick (s : ι → Front.Data F)
    (b : Budget T) (p : ∀ i, ((s i).1.1:ℝ) ≤ T i) :
    Paid F s (fun i => pick (s i)) T := by
  have g := Paid.input.pair (pay_center s b p)
  exact g.fst.pair (g.snd.pair (g.seq (pay_choose _ b p)))

theorem pay_fast (s : ι → Front.Data F) (v : ∀ i, Sound (s i))
    (u : ∀ i, (fee (s i):ℝ) ≤ T i) : Paid F s (fun i => scanAll (s i)) T := by
  have n (i) : ((s i).1.1:ℝ)+1 ≤ T i := by
    apply le_trans _ (u i)
    exact_mod_cast Nat.le_add_right _ _
  have b : Budget T := fun i => by linarith [n i,Nat.cast_nonneg (α:=ℝ) (s i).1.1]
  refine (pay_pick s b (fun i => by linarith [n i])).seq
    ((pay_all _ v (fun i => fits (v i) _) (fun _ => le_rfl)).grow 400 ?_)
  intro i
  exact (Nat.cast_le.mpr (bound (v i))).trans (by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (u i) (by positivity))


end NR15.Rake
