import NR15.Cedar.Path

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cedar

open NR53 NR53.Front NR53.Phys NR53.Phys.Roll NR53.Phys.Reader NR53.Phys.Reader.Collect
open NR53.Branched NR53.Branched.Refill NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l t r s b : ℕ}
  {z : Layer F} {f g y : Replace.Packet F}
  {i j : Fin n} {x : Refill.File F} {a : Fin n → Fin n} {p : Fin n → ℤ}
  {S : Set (Fin n)} {h : Fin n → Pile F} {d : Plate F n}
  {u v : Pile F}

theorem from_file (x : Refill.File F) (i k : ℕ) :
    path (x.cell i k).2.2 (x.cell i k).1 = code x.tape i k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change path (x.write i k (x.cell i k)).2.2 (x.write i k (x.cell i k)).1 = _
    rw [File.write,code]
    cases e : (x.tape.2.1.2 k).2.2.2.2 i <;>
      simp only [File.flags,e,ite_true,Bool.false_eq_true,ite_false,add,ih,decide_eq_true_eq]
    rfl

def packed (z : Layer F) (i : ℕ) := path (z.2.2 i) (z.1.2.1 i)

theorem played (p : x.width = n) (i : Fin n) :
    path (x.towers i.val) (x.heads i.val) = film x.tape i.val := by
  simp only [File.towers,File.heads,File.line,p,tab_in _ _ i.isLt]
  exact from_file ..

theorem pushed (w : z.1.1.1 = n) (i : Fin n) :
    film (push z f) i.val =
      if Collect.area z (pivot z) i.val then
        (pivot z,(z.2.2 (pivot z)).1,(Pile.top (z.2.2 i.val)).2.2.1) :: film f i.val
      else film f i.val := by
  change code (push z f) i.val (f.1+1) = _
  rw [code,old (Collect.Prefix.append z f) le_rfl]
  have d : (push z f).2.1.2 f.1 = (line z (pivot z)).1 := store_same .. 
  have q : (push z f).2.2 f.1 = (line z (pivot z)).2 := store_same ..
  simp only [item,d,q,Collect.line,Collect.column,w,tab_in _ _ i.isLt,Int.toNat_natCast,film]
  cases hv : Collect.area z (pivot z) i.val <;> simp


end NR15.Cedar
