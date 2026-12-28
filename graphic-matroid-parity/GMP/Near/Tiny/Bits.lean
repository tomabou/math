import GMP.Near.Tiny.Probes

/-!
# Collecting one checked predicate per cell into a short integer

The loop multiplies by two and adds a single bit each time.
The predicate may use a separately charged subroutine.
-/

namespace GMP.Near.Tiny

open GMP.Near.Micro GMP.Cost GMP.Queries.Digit GMP.Near.Fixed GMP.Reduction.ArrayCode

abbrev Cursor (X : Type) := X × ℕ × ℕ × ℕ

variable {X : Type} {n : X → ℕ} {f : X × ℕ → Run Bool}

def readBit (f : X × ℕ → Run Bool) (z : Cursor X) := f (z.1,z.2.1)
def insertBit (z : Cursor X × Bool) :=
  (z.1.2.2.1+z.1.2.2.2*z.2.toNat,z.1.2.2.2*2)

def insertFormula (X : Type) : Formula Bit (insertBit (X := X)) := by fixed_formula
def seedFormula (X : Type) : Formula Bit (fun _ : X => ((0,1) : ℕ × ℕ)) := by fixed_formula

def bitStep (f : X × ℕ → Run Bool) := Fixed.pass (readBit f)
  (Code.fixed (fun _ => 0) (insertFormula X)).run

def bits (len : Formula Bit n) (f : X × ℕ → Run Bool) (x : X) :=
  let r := execute (Code.fixed n len).run (Code.fixed n (seedFormula X)).run (bitStep f) x
  (r.1.1,r.2)

theorem checkedReadBit (ok : Checked Bit (fun z => keep z (f z))) :
    Checked Bit (fun z => keep z (readBit f z)) := by
  have pre : Move Bit (fun z : Cursor X => (z.2.2,z.1,z.2.1)) := by certify_cost
  have post : Move Bit (fun z : (ℕ × ℕ) × (X × ℕ) × Bool =>
      ((z.2.1.1,z.2.1.2,z.1),z.2.2)) := by certify_cost
  exact .output (.input pre (.frame ok)) post

theorem checkedBits (len : Formula Bit n) (ok : Checked Bit (fun z => keep z (f z))) :
    Checked Bit (fun x => keep x (bits len f x)) := by
  have tick := checkedPass (checkedReadBit ok) (Code.fixed (fun _ => 0) (insertFormula X)).checked
  exact checkedTrim (checkedExecute (Code.fixed n len).checked
    (Code.fixed n (seedFormula X)).checked tick) .fst

def bitAt (f : X × ℕ → Run Bool) (x : X) (i : ℕ) := (f (x,i)).1.toNat

theorem bits_value (len : Formula Bit n) (f : X × ℕ → Run Bool) (x : X) :
    (bits len f x).1 = Micro.encode 2 (bitAt f x) (n x) := by
  let g := packStep (fun _ : X => 2) (bitAt f)
  have val (z : Cursor X) : (bitStep f z).1 = g z := by
    simp only [g,bitStep,Fixed.pass,Cost.bind_val,Code.value]
    rfl
  simp only [bits,execute,Cost.bind_val,Code.value]
  rw [loop_result _ _ _ _ val]
  exact congrArg Prod.fst (packed (fun _ : X => 2) (bitAt f) x (n x))

end GMP.Near.Tiny
