import GMP.Time.Sparse
import GMP.Near.Micro.Strings

/-!
# Single-location updates used by the geometric index

A read goes through the checked sparse-table operation. An update
first computes its address and value, then writes exactly one word.
-/

namespace GMP.Near.Geo

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Micro GMP.Near.Fixed

def read (z : Sparse × ℕ) := z.1.value z.2
def readFormula : Formula Bit read := Formula.lift Sparse.probe_checked

def blank (n : ℕ) := (Sparse.reserve n).1
def put (z : Sparse) (i v : ℕ) := (Sparse.setAt (z,i,v)).1

@[simp] theorem blank_size (n : ℕ) : (blank n).size = n := rfl
@[simp] theorem blank_read (n i : ℕ) : read (blank n,i) = 0 := rfl

@[simp] theorem put_size (z : Sparse) (i v : ℕ) : (put z i v).size = z.size :=
  Sparse.size_setAt z i v

theorem put_read {z : Sparse} {i : ℕ} (hi : i < z.size) (v j : ℕ) :
    read (put z i v,j) = if i = j then v else read (z,j) := Sparse.value_setAt hi v j

theorem put_at {z : Sparse} {i : ℕ} (hi : i < z.size) (v : ℕ) : read (put z i v,i) = v := by
  rw [put_read hi,ite_eq_left rfl]

theorem outside {z : Sparse} {i j : ℕ} (ne : i ≠ j) (v : ℕ) :
    read (put z i v,j) = read (z,j) := by
  by_cases fit : i < z.size
  · rw [put_read fit,ite_eq_right ne]
  simp [read,put,Sparse.setAt,branch,Cost.lt,fit,ret]

variable {X S : Type} {w : X → ℕ} {f : X × S → S}

structure Edit {X S : Type} (w : X → ℕ) (f : X × S → S) where
  run : X × S → Run S
  checked : Checked Bit (fun z => keep z.1 (run z))
  value : ∀ z, (run z).1 = f z
  time : Poly (fun z : X × S => w z.1) (fun z => (run z).2)

def assign (p : X × Sparse → Run (ℕ × ℕ)) (z : X × Sparse) :=
  Cost.bind (p z) fun t => Sparse.setAt (z.2,t)

theorem checkedAssign {p : X × Sparse → Run (ℕ × ℕ)}
    (h : Checked Bit (fun z => keep z (p z))) :
    Checked Bit (fun z => keep z.1 (assign p z)) :=
  .pipe h (.input .assoc (.frame Sparse.setAt_checked))

def Edit.write {p : X × Sparse → ℕ × ℕ}
    (code : Code (fun z : X × Sparse => w z.1) p) :
    Edit w (fun z => put z.2 (p z).1 (p z).2) where
  run := assign code.run
  checked := checkedAssign code.checked
  value z := by rw [assign,Cost.bind_val,code.value]; rfl
  time := (code.time.plus 37).mono (by
    intro z
    rw [assign,Cost.bind_cost]
    exact (Nat.add_le_add_right (Nat.add_le_add_left (Sparse.bound_setAt _ _ _) _) 1).trans_eq
      (Nat.add_assoc _ _ _))

end GMP.Near.Geo
