import GMP.Near.Micro.Scan
import GMP.Near.Micro.Pred

/-!
# Two linear scans for the scalar predecessor index

The first pass inserts the highest differences. The second pass
writes the marked bits of each key as one short field. Both passes
use only individual scalar operations.
-/

namespace GMP.Near.Micro.Pred

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed

abbrev Source (X : Type) := Catalog × X
abbrev Change (X : Type) := Source X × ℕ × ℕ
abbrev Append (X : Type) := (Source X × ℕ) × ℕ × Word

variable {X : Type} {n : X → ℕ} {v : X → ℕ → ℕ}

def delta (k : ℕ) (v : X → ℕ → ℕ) (z : Change X) :=
  let x := z.1.2
  let i := z.2.1
  let p := difference k (z.1.1.1,v x (i-1),v x i)
  mark z.2.2 p

def add (k : ℕ) (v : X → ℕ → ℕ) (z : Append X) :=
  let c := z.1.1.1
  let b := c.2.1.2.1
  let r := v z.1.1.2 z.2.1
  let a := extract k (c.1,z.1.2,r)
  (z.2.2.1+z.2.2.2*a.1,z.2.2.2*b)

def deltaFormula (k : ℕ) (p : Formula Bit (fun z : X × ℕ => v z.1 z.2)) :
    Formula Bit (delta k v) := by
  let back : Formula Bit (fun z : Change X => z.2.1-1) := by fixed_formula
  let prev := back.save (Formula.focus (h := fun z : Change X × ℕ =>
    (z.1.1.2,z.2)) (by certify_cost) p)
  let now := Formula.focus (h := fun z : Change X => (z.1.2,z.2.1)) (by certify_cost) p
  let diff := (prev.pair now).save (Formula.focus (h := fun z : Change X × Word =>
    (z.1.1.1.1,z.2)) (by certify_cost) (differenceFormula k))
  exact diff.save (e := fun z : Change X × ℕ => mark z.1.2.2 z.2) (by fixed_formula)

def addFormula (k : ℕ) (p : Formula Bit (fun z : X × ℕ => v z.1 z.2)) :
    Formula Bit (add k v) := by
  let now := Formula.focus (h := fun z : Append X => (z.1.1.2,z.2.1)) (by certify_cost) p
  let read := now.save (Formula.focus (h := fun z : Append X × ℕ =>
    (z.1.1.1.1.1,z.1.1.2,z.2)) (by certify_cost) (extractFormula k))
  exact read.save (e := fun z : Append X × Word =>
    (z.1.2.2.1+z.1.2.2.2*z.2.1,z.1.2.2.2*z.1.1.1.1.2.1.2.1)) (by fixed_formula)

def fill (k : ℕ) (n : X → ℕ) (v : X → ℕ → ℕ) (z : Source X) :=
  let m := sweep (fun i s => delta k v (z,i,s)) 0 (n z.2)
  let b := sweep (fun i s => add k v ((z,m),i,s)) (0,1) (n z.2)
  (m,b.1)

def prepare (k : ℕ) (size : Formula Bit n) (p : Formula Bit (fun z : X × ℕ => v z.1 z.2)) :
    Scan (fun z : Source X => n z.2) (fill k n v) := by
  let len := Formula.focus (h := fun z : Source X => z.2) (.snd .arg) size
  let m := Scan.loop len (.pure .index (.lit .index 0)) (deltaFormula k p)
  let len' := Formula.focus (h := fun z : Source X × ℕ => z.1) (.fst .arg) len
  let start : Formula Bit (fun _ : Source X × ℕ => ((0 : ℕ),(1 : ℕ))) := by fixed_formula
  let b := Scan.loop len' start (addFormula k p)
  exact (m.stage b).map (.split .arg .fst)

end GMP.Near.Micro.Pred
