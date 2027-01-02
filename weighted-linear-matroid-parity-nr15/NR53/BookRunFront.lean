import NR53.BookRunInside
import NR53.RegistryTop

/-! Tabulate the live heads without forming a table of slot versions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restitch.Slim
open Finset Front Phys Postorder.Split Contacts.Remap Refill Refill.Fast Packing Recovery
variable {F : Type} [Field F] [DecidableEq F] {i j k a b m n o t h r p : ℕ}
  {x : Refill.File F} {v : Ranges} {tip : Mem ℕ} {ι : Type*} {T : ι → ℝ}

def fronts (z : Library F) := tab vacantPointer z.1.file.width (fun i =>
  (slotAt (z,z.1.file.count,i)).head)

theorem front_fee (q : Cache F) : (q.1.1.1.width:ℝ)*Fast.price q ≤ bookCost q := by
  have v : logFactor q.1.1.2.1.1 < q.1.1.2.1.1+2 := Nat.log_lt_self _ (by omega)
  have e : Fast.price q ≤ (q.1.1.2.1.1:ℝ)+1 := by
    unfold Fast.price; exact_mod_cast Nat.le_of_lt_succ v
  rw [mul_comm]
  apply le_trans _ (book_room q)
  apply le_trans _ (le_add_of_nonneg_right
    (mul_nonneg (by positivity) (zero_le_one.trans (step_size q).2.2)))
  exact mul_le_mul e (le_add_of_nonneg_right zero_le_one) (by positivity) (by positivity)

theorem pay_fronts (a : ι → Library F) :
    Paid F a (fun i => fronts (a i)) (fun i => bookCost (a i).1.fast) := by
  let n := fun i => (a i).1.file.width
  have b : Budget (fun i => bookCost (a i).1.fast) := fun i =>
    (space _).2.2.2.trans (book_room _)
  have y := Fixed.var (F:=F) (X:=Library F)
  have w := Fixed.var (F:=F) (X:=Library F × ℕ)
  refine Paid.tabulate (n:=n) (base:=fun _ => vacantPointer)
    (f:=fun i j => (slotAt (a i,(a i).1.file.count,j)).head)
    (U:=fun i => Fast.price (a i).1.fast) b (fun _ => price_pos _) 1
    (fun _ => by rw [Nat.cast_one,one_mul];exact front_fee _)
    ((fix_size y.fst.fst.fst.fst.fst.fst).paid a b) (Bind.fix_ptr.paid a b) ?_
  have p := w.fst.pair ((fix_records w.fst.fst.fst.fst.fst.fst.fst).pair w.snd)
  exact (p.paid (fun j : Tick n => (a j.1,j.2.val)) (fun _ => price_pos _)).seq
    (pay_header _).fst.snd

end NR53.Branched.Restitch.Slim
