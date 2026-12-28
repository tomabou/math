import GMP.Near.Short.Write
import GMP.Near.Bins.Release

/-!
# Recovering rectangle-specific comparisons

The first registration at a vertex supplies an original row
number. Empty lists need no numerical data. All vertices use
the same upper bound on the number of comparisons, with unused
slots available for inert thresholds.
-/

namespace GMP.Near.Short

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Bins GMP.Near.Fixed

abbrev Cut := ℕ × ℕ
abbrev Matrix := ℕ → ℕ → Cut
abbrev Call (E : Type) := (Depot × ℕ) × E

structure Picker (E : Type) where
  call : E × ℕ × ℕ → Run Cut
  checked : Checked Bit (fun z => keep z.1 (call z))

variable {E : Type}

def sample (z : Depot) (u : ℕ) :=
  let a := z.1.2
  load a.2.1.1 (first a u)

def representative (z : Depot) (u : ℕ) := Bins.row (file z) (sample z u)

def amount (v : Call E) := owners (file v.1.1)*v.1.2

def atSlot (w : Call E × ℕ) :=
  let z := w.1.1.1
  let K := w.1.1.2
  let u := w.2/K
  let j := w.2%K
  (decide (0 < number z.1.2 u),representative z u,j)

def amountFormula (E : Type) : Formula Bit (amount (E := E)) := by fixed_formula
def slotFormula (E : Type) : Formula Bit (atSlot (E := E)) := by
  unfold atSlot representative sample
  fixed_formula

def readSlot (p : Picker E) (w : Call E × ℕ) :=
  Cost.bind ((slotFormula E).run w) fun z =>
  Cost.branch (ret z.1) (fun _ => p.call (w.1.2,z.2)) (fun _ => ret (0,0))

def lines (p : Picker E) (v : Call E) : Run Cuts :=
  let y := produce (0,0) (amountFormula E) (readSlot p) v
  ((v.1.2,y.1),y.2)

theorem checkedReadSlot (p : Picker E) :
    Checked Bit (fun w => keep w (readSlot p w)) := by
  have pre : Move Bit (fun v : (Call E × ℕ) × Bool × Cut =>
      ((v.1.1.1,v.1.2),v.1.1.2,v.2.2)) := by certify_cost
  have post : Move Bit (fun v : ((Depot × ℕ) × ℕ) × E × Cut =>
      (((v.1.1,v.2.1),v.1.2),v.2.2)) := by certify_cost
  have blank : Move Bit (fun v : (Call E × ℕ) × Bool × Cut =>
      (v.1,(0 : ℕ),(0 : ℕ))) := by certify_cost
  unfold readSlot
  apply letKeep (slotFormula E).check
  apply branchKeep
  · exact .value .bit (.fst (.snd .arg))
  · exact .output (.input pre (.frame p.checked)) post
  exact .value blank

theorem checkedLines (p : Picker E) :
    Checked Bit (fun v => keep v (lines p v)) := by
  have post : Move Bit (fun y : Call E × Array Cut => (y.1,y.1.1.2,y.2)) := by
    certify_cost
  exact .output (checkedProduce (.pair .index .index) (0,0)
    (amountFormula E) (checkedReadSlot p)) post

end GMP.Near.Short
