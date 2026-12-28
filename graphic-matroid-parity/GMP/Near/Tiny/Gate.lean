import GMP.Near.Tiny.Columns

/-!
# Combining the raw bit, the correction and the local filter
-/

namespace GMP.Near.Tiny

open GMP.Near.Micro GMP.Cost GMP.Queries.Digit GMP.Near.Fixed

def mask (q : Packet) (b : Bool) := if b then q.2.2.2.2.1 else q.2.2.2.1
def excluded (q : Packet) := q.2.2.2.2.2

def bit (x : Task) := field 2 (mask x.2.1 (raw x)) (label x)
def shade (x : Task) := color x.1 x.2.1.1 x.2.2

def accepts (x : Task) :=
  decide (0 < shade x) && !decide (shade x = excluded x.2.1) && decide (bit x = 1)

def bitCode : Code taskSize bit := by
  let v : Code taskSize (fun x => mask x.2.1 (raw x)) :=
    rawCode.after (g := fun y => mask y.1.2.1 y.2) (by fixed_formula)
  unfold bit field
  exact v.digit (Code.number _ 2) labelCode labelPoly

def shadeCode : Code taskSize shade := componentCode 4

def acceptCode : Code taskSize accepts := by
  let p := shadeCode.both bitCode
  unfold accepts
  exact p.after (g := fun y => decide (0 < y.2.1) && !decide (y.2.1 = excluded y.1.2.1) &&
    decide (y.2.2 = 1)) (by fixed_formula)

theorem accepts_iff (x : Task) : accepts x = true ↔
    0 < shade x ∧ shade x ≠ excluded x.2.1 ∧ bit x = 1 := by
  simp [accepts,and_assoc]

end GMP.Near.Tiny
