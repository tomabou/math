import GMP.Near.Tiny.Collect

/-!
# Producing the corrected table mask of one copy and one owner
-/

namespace GMP.Near.Tiny

open GMP.Near.Micro GMP.Cost GMP.Queries.Digit GMP.Near.Fixed GMP.Reduction.ArrayCode

abbrev Copy (E : Type) := (E × Slots) × ℕ
abbrev Cell (E : Type) := Copy E × ℕ

def firstName (x : Slots) := (Short.name x.1.2.1.1.2 x.2 0).1
def extent (x : Slots) := Short.extent x.1.2.1.1.2 x.2
def count (x : Slots) := if 0 < extent x then cells x.1.1 else 0

def queryCell (k : ℕ) (x : Slots) (l a : ℕ) : Bins.Task :=
  (l,x.2,firstName x,synthetic k x a)

def cellCountFormula : Formula Bit count := by
  have eq (d) : cells d = unitSize d * unitSize d * unitSize d * unitSize d := by
    simp only [cells,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  have h : count = fun x => if 0 < extent x then
      unitSize x.1.1*unitSize x.1.1*unitSize x.1.1*unitSize x.1.1 else 0 := by
    funext x
    rw [count,eq]
  have q : Formula Bit (fun x : Slots => if 0 < extent x then
      unitSize x.1.1*unitSize x.1.1*unitSize x.1.1*unitSize x.1.1 else 0) := by fixed_formula
  exact h.symm ▸ q

variable {E : Type}

def countFormula (E : Type) : Formula Bit (fun z : Copy E => count z.1.2) :=
  Formula.focus (by certify_cost) cellCountFormula

def queryFormula (k : ℕ) (E : Type) :
    Formula Bit (fun z : Cell E => queryCell k z.1.1.2 z.1.2 z.2) := by
  let r := Formula.focus (h := fun z : Cell E => (z.1.1.2,z.2)) (by certify_cost)
    (syntheticFormula k)
  unfold queryCell
  exact r.save (e := fun z => (z.1.1.2,z.1.1.1.2.2,firstName z.1.1.1.2,z.2))
    (by fixed_formula)

def ask (k : ℕ) (g : Bins.Gate E) (v : Cell E) :=
  Cost.bind ((queryFormula k E).run v) fun q => g.call (v.1.1.1,q)

def corrector (k : ℕ) (g : Bins.Gate E) := bits (countFormula E) (ask k g)

theorem checkedAsk (k : ℕ) (g : Bins.Gate E) :
    Checked Bit (fun v => keep v (ask k g v)) := by
  have pre : Move Bit (fun z : Cell E × Bins.Task =>
      ((z.1.1.1.2,z.1.1.2,z.1.2),z.1.1.1.1,z.2)) := by certify_cost
  have post : Move Bit (fun z : (Slots × ℕ × ℕ) × (E × Bins.Task) × Bool =>
      ((((z.2.1.1,z.1.1),z.1.2.1),z.1.2.2),z.2.2)) := by certify_cost
  exact .bind (queryFormula k E).check (.output (.input pre (.frame g.check)) post)

theorem checkedCorrector (k : ℕ) (g : Bins.Gate E) :
    Checked Bit (fun v => keep v (corrector k g v)) :=
  checkedBits (countFormula E) (checkedAsk k g)

end GMP.Near.Tiny
