import GMP.Trail.Sequence
import GMP.Near.Fixed.Compile
import GMP.Graphic.Pivot

/-!
# The scalar doubling table

The four cells per raw coordinate store the position name,
parent coordinate, level and rank in the cut hierarchy. The
stride array is flat, with increasing widths indexed by rows.
-/

namespace GMP.Trail

open GMP.Cost GMP.Graphic GMP.Near.Fixed

variable {C i j k a b N : ℕ} {f : ℕ → ℕ} {l u v : List ℕ}

abbrev Slot := ℕ × ℕ × ℕ × ℕ
abbrev Bank := Array Slot
abbrev Atlas := Bank × Array Jump

def slot (p : Bank) (i : ℕ) := p[i]?.getD (0,0,0,0)
def link (p : Bank) (i : ℕ) := (slot p i).2.1

def jumpAt (a : Atlas) (j i : ℕ) := a.2[j * a.1.size + i]?.getD (0,0,0)

def assemble (z : ℕ × Atlas) : Jump :=
  let n := z.2.1.size
  let i := z.1 % n
  if z.1 < n then
    if i = 0 then (0,0,0) else (link z.2.1 i,i,1)
  else
    let w := z.1 - n
    let p := z.2.2[w]?.getD (0,0,0)
    let q := z.2.2[w - i + p.1]?.getD (0,0,0)
    stitch p q

def assembler : Formula Bit assemble := by fixed_formula

def place (z : ℕ × Atlas) : Run Atlas :=
  Cost.bind (assembler.run z) fun p => Cost.edit z.2 z.1 p

theorem place_checked : Checked Bit place := by certify_cost [assembler.check]

theorem place_eq (a : Atlas) (i : ℕ) :
    place (i,a) = ((a.1,a.2.setIfInBounds i (assemble (i,a))), (assembler.run (i,a)).2+2) := by
  unfold place
  simp only [Cost.bind,assembler.value,Cost.edit,Cost.write,Nat.add_assoc]

theorem base (a : Atlas) (t : Track (link a.1) a.1.size i l) :
    assemble (i,a) = jump 0 l := by
  rw [jump_first _ t]
  simp only [assemble,Nat.mod_eq_of_lt t.bound,ite_eq_left t.bound]
  split <;> simp_all only

theorem double (a : Atlas) (j i : ℕ) (lt : i < a.1.size) :
    assemble ((j+1)*a.1.size+i,a) =
      let p := jumpAt a j i
      stitch p (jumpAt a j p.1) := by
  have no : ¬ (j+1)*a.1.size+i < a.1.size := by rw [Nat.succ_mul]; omega
  have div : ((j+1)*a.1.size+i) % a.1.size = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt lt]
  have off : (j+1)*a.1.size+i-a.1.size = j*a.1.size+i := by rw [Nat.succ_mul]; omega
  simp only [assemble,ite_eq_right no,div,off,Nat.add_sub_cancel,jumpAt]

end GMP.Trail
