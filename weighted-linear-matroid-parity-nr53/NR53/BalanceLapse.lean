import NR53.BalanceArchive

/-! Index the duration on a single axis by postorder slot. The resulting function is used only in the proof. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect.Balance
open Roll Finset Front Wedge Wedge.Spin Wedge.Spin.Fold Branched.Reduce
open scoped Classical
variable {F : Type} [Field F] {n k m e j q b : ℕ}
  {z : Layer F} {i : Fin n} {h : Pile F} {s : ℤ}
  {x y : Slip F (Fin n)} {xs ys us vs : List (Slip F (Fin n))}
  {t u : Replace.Packet F} {ι : Type*} {f : ℤ → F}

def ageAt (t : Replace.Packet F) (i o : ℕ) :=
  ∑ k ∈ range o, if (t.2.1.2 k).2.2.2.2 i then (t.2.1.2 k).2.2.2.1 else 0

def suffix (t : Replace.Packet F) (i o : ℕ) := ageAt t i t.1 - ageAt t i o

theorem suffix_end (t : Replace.Packet F) (i : ℕ) : suffix t i t.1 = 0 := sub_self _

theorem suffix_succ (t : Replace.Packet F) (i k : ℕ) :
    suffix t i k = suffix t i (k+1) +
      if (t.2.1.2 k).2.2.2.2 i then (t.2.1.2 k).2.2.2.1 else 0 := by
  simp only [suffix,ageAt,sum_range_succ]
  ring

theorem by_slot (r : Read (Branched.orderTag n t) 0 xs) (a : Fits i f (suffix t i.val xs.length) xs)
    (v : k < xs.length) (m : (t.2.1.2 k).2.2.2.2 i.val = true) (u : i.val ≠ (t.2.1.2 k).1) :
    f (suffix t i.val k) - f (suffix t i.val (k+1)) = t.2.2 k i.val := by
  induction xs with
  | nil => simp at v
  | cons x xs ih =>
    rw [Read,Nat.zero_add,has_note] at r
    rw [Fits,List.length_cons] at a
    have p : suffix t i.val xs.length = suffix t i.val (xs.length+1) + spent i x := by
      rw [suffix_succ,spent]
      change _ + (if (fetch t xs.length).1.2.2.2.2 i.val then (fetch t xs.length).1.2.2.2.1 else 0) = _
      by_cases z : i ∈ x.domain <;> simp [r.1.2.area i,r.1.2.time,z]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ v) with y|y
    · subst k
      have e := (r.1.2.area i).mp m
      have c : i ≠ x.center := fun h => u ((congrArg Fin.val h).trans r.1.2.pin.symm)
      rw [p,spent,ite_eq_left e,a.1 e,delta,ite_eq_right c,sub_zero]
      exact (r.1.2.row i).symm
    exact ih r.2 (p.symm ▸ a.2) y

end NR53.Phys.Reader.Collect.Balance
