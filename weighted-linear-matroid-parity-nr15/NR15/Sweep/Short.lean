import NR15.Flag.Interval
import NR15.Flag.Short
import NR53.PaidSplit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Sweep

open NR53 NR53.Windows NR53.Nested Finset
open NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Batch F} {i j n m c p : ℕ} {δ : ℝ}

def sets (x : Batch F) (i : ℕ) := enumerate (fun j => x.2.1 j i) (rank x)
def book (x : Batch F) := tab (0,fun _ => 0) (rows x) (sets x)
def short (x : Batch F) : Short.Input F :=
  (x.1.1,rank x,x.2.1,x.2.2.1,x.2.2.2,book x)

theorem lists (hi : i < rows x) : Lists (fun j => x.2.1 j i) (rank x) (Short.ids (short x) i) := by
  change Lists _ _ (book x i)
  rw [book,tab_in _ _ hi]
  exact enumerate_spec _ _

theorem ready (a : Interval.Supported x) : Short.Ready (short x) :=
  ⟨fun _ h => lists h, a.support⟩

def prep (x : Batch F) := rows x * (rank x + 1) + 1

theorem pay_book (x : I → Batch F) :
    Paid F x (fun i => book (x i)) (fun i => (prep (x i) : ℝ)) := by
  let n := fun i => rows (x i)
  let U := fun i => ((rank (x i)+1:ℕ):ℝ)
  have h : Budget (fun i => (prep (x i):ℝ)) := fun i => Nat.one_le_cast.mpr (Nat.succ_pos _)
  have u : Budget U := fun i => Nat.one_le_cast.mpr (Nat.succ_pos _)
  have f := Fixed.var (F:=F) (X:=Batch F)
  refine Paid.tabulate (n:=n) (f:=fun i => sets (x i)) h u 1
    (fun i => by simp only [U,n,prep,Nat.cast_one,one_mul,Nat.cast_add,Nat.cast_mul];
                 exact le_add_of_nonneg_right zero_le_one)
    (f.fst.fst.fst.paid x h) (((Fixed.num 0).pair (Fixed.num 0).empty).paid x h) ?_
  have g := Fixed.var (F:=F) (X:=Batch F × ℕ)
  have z := Fixed.var (F:=F) (X:=(Batch F × ℕ) × ℕ)
  exact g.fst.fst.snd.snd.enumerate ((z.fst.fst.snd.fst.get z.snd).get z.fst.snd)
    (fun i : Tick n => (x i.1,i.2.val)) (fun i => u i.1)
    (fun _ => Nat.cast_le.mpr (Nat.le_succ _))

theorem pay_short (x : I → Batch F) :
    Paid F x (fun i => short (x i)) (fun i => (prep (x i) : ℝ)) := by
  have h := Paid.input (F:=F) (a:=x) (T:=fun i => (prep (x i) : ℝ))
  exact h.fst.fst.pair (h.fst.snd.snd.pair (h.snd.fst.pair
    (h.snd.snd.fst.pair (h.snd.snd.snd.pair (pay_book x)))))


end NR15.Sweep
