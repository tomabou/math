import NR15.Sweep.Short

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Sweep

open NR53 NR53.Windows NR53.Nested Finset
open NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Batch F} {i j n m c p : ℕ} {δ : ℝ}

def sparse (x : Batch F) := Short.run (short x)
def cost (x : Batch F) (w : ℕ) := rows x * (cols x * (w+1) + 1) + 1

theorem pay_run (x : I → Batch F) (w : I → ℕ)
    (d : ∀ i, ∀ j < rows (x i), (Short.ids (short (x i)) j).1 ≤ w i) :
    Paid F (fun i => short (x i)) (fun i => sparse (x i))
      (fun i => (cost (x i) (w i):ℝ)) := by
  let n := fun i => rows (x i)
  let m := fun i => cols (x i)
  let a := fun i => short (x i)
  let t := fun i => (cost (x i) (w i):ℝ)
  let u := fun i => ((m i*(w i+1)+1:ℕ):ℝ)
  have bt : Budget t := fun i => Nat.one_le_cast.mpr (Nat.succ_pos _)
  have bu : Budget u := fun i => Nat.one_le_cast.mpr (Nat.succ_pos _)
  let q := fun j : Tick n => (a j.1,j.2.val)
  have f := Fixed.var (F:=F) (X:=Short.Input F)
  have e : Paid F a n t := f.fst.fst.paid a bt
  refine Paid.tabulate (n:=n) (f:=fun i j => tab 0 (m i) (Short.query (a i) j))
    bt bu 1 (fun i => ?_) e ((Fixed.lit 0).empty.paid a bt) ?_
  · rw [Nat.cast_one,one_mul]
    exact (Nat.cast_mul _ _).symm.le.trans (Nat.cast_le.mpr (Nat.le_succ _))
  have p : Budget (fun i : Tick n => ((w i.1+1:ℕ):ℝ)) :=
    fun _ => Nat.one_le_cast.mpr (Nat.succ_pos _)
  have b' : Budget (fun i : Tick n => u i.1) := fun i => bu i.1
  have c := (Fixed.var (F:=F) (X:=Short.Input F × ℕ)).fst.fst.snd
  refine Paid.tabulate (n:=fun i : Tick n => m i.1)
    (f:=fun i j => Short.query (a i.1) i.2.val j)
    b' p 1 (fun i => ?_) (c.paid q b') ((Fixed.lit 0).paid q b') ?_
  · rw [Nat.cast_one,one_mul]
    exact (Nat.cast_mul _ _).symm.le.trans (Nat.cast_le.mpr (Nat.le_succ _))
  exact Short.paid_query _ (fun i => p i.1)
    (fun i => Nat.cast_le.mpr ((d _ _ i.1.2.isLt).trans (Nat.le_succ _)))

def cover (x : Batch F) (w : ℕ) :=
  ∀ i < rows x, #(group (rank x) (fun j => x.2.1 j i)) ≤ w

theorem pay_sparse (x : I → Batch F) (w : I → ℕ) (b : ∀ i, cover (x i) (w i)) :
    Paid F x (fun i => sparse (x i))
      (fun i => ((prep (x i) + cost (x i) (w i):ℕ):ℝ)) :=
  ((pay_short x).mono (U := fun i => ((prep (x i) + cost (x i) (w i):ℕ):ℝ))
    (fun _ => Nat.cast_le.mpr (Nat.le_add_right _ _))).seq
  ((pay_run x w (fun i j hj => (list_card (lists hj)).le.trans (b i j hj))).mono
    (fun _ => Nat.cast_le.mpr (Nat.le_add_left _ _)))


end NR15.Sweep
