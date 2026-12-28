import GMP.Near.Short.Tests
import GMP.Near.Micro.Pred

/-!
# Immutable local coordinates for both small-list implementations

A small list uses the axis-zero order for its registration numbers.
The four orders already prepared for the ordinary lists are copied
once into the local chart. Only small vertices have nonempty public
intervals in the chart. Each name continues to refer to the
original row, including when a row is registered more than once.
-/

namespace GMP.Near.Short

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Bins GMP.Near.Fixed

abbrev Head := ℕ × ℕ
abbrev Point := ℕ × Radix.Key × Radix.Key
abbrev Library := Array Head × Array Point × Array Radix.Key
abbrev Input := Graph × Depot

def zero : Radix.Key := (0,0,0,0)
def blank : Point := (0,zero,zero)

def title (v : Input × ℕ) : Head :=
  let a := v.1.2.1.2
  let u := v.2
  (first a u,if u = 0 then 0 else if small v.1.1 u then number a u else 0)

def positions (a : Prepared) (i r : ℕ) : Radix.Key :=
  (Cascade.inverseAt a.2.1.2 i-r,Cascade.inverseAt a.2.2.1.2 i-r,
   Cascade.inverseAt a.2.2.2.1.2 i-r,Cascade.inverseAt a.2.2.2.2.2 i-r)

def point (v : Input × ℕ) : Point :=
  let a := v.1.2.1.2
  let i := load a.2.1.1 v.2
  let y := record (file v.1.2) i
  let offset := first a y.1
  (y.2.1,y.2.2,positions a i offset)

def order (v : Input × ℕ) : Radix.Key :=
  let s := file v.1.2
  let a := v.1.2.1.2.2
  let i := v.2
  ((record s (load a.1.1 i)).2.2.1,(record s (load a.2.1.1 i)).2.2.2.1,
   (record s (load a.2.2.1.1 i)).2.2.2.2.1,(record s (load a.2.2.2.1 i)).2.2.2.2.2)

def size (v : Input) := owners (file v.2)
def amountOf (v : Input) := Bins.length v.2

def sizeFormula : Formula Bit size := by fixed_formula
def amountOfFormula : Formula Bit amountOf := by fixed_formula
def titleFormula : Formula Bit title := by fixed_formula
def pointFormula : Formula Bit point := by fixed_formula
def orderFormula : Formula Bit order := by fixed_formula

def setup := Fixed.both (table sizeFormula titleFormula (0,0))
  (Fixed.both (table amountOfFormula pointFormula blank)
    (table amountOfFormula orderFormula zero))

theorem checkedSetup : Checked Bit (fun v => keep v (setup v)) :=
  checkedBoth (checkedTable sizeFormula titleFormula (0,0))
    (checkedBoth (checkedTable amountOfFormula pointFormula blank)
      (checkedTable amountOfFormula orderFormula zero))

structure Listed (v : Input) (L : Library) : Prop where
  heads : Fixed.Exact (size v) (fun i => title (v,i)) L.1
  points : Fixed.Exact (amountOf v) (fun i => point (v,i)) L.2.1
  order : Fixed.Exact (amountOf v) (fun i => Short.order (v,i)) L.2.2

theorem setup_spec : ∃ C, ∀ v, Listed v (setup v).1 ∧
    (setup v).2 ≤ C*(size v+amountOf v+1) := by
  obtain ⟨A,heads⟩ := table_spec sizeFormula titleFormula (0,0)
  obtain ⟨B,points⟩ := table_spec amountOfFormula pointFormula blank
  obtain ⟨D,orders⟩ := table_spec amountOfFormula orderFormula zero
  refine ⟨A+B+D+4,?_⟩
  intro v
  obtain ⟨ah,ac⟩ := heads v
  obtain ⟨bh,bc⟩ := points v
  obtain ⟨dh,dc⟩ := orders v
  refine ⟨⟨ah,bh,dh⟩,?_⟩
  simp only [setup,Fixed.both,Cost.bind,ret,Nat.mul_add,Nat.add_mul,Nat.mul_one] at ac bc dc ⊢
  omega

end GMP.Near.Short
