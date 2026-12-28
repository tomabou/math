import GMP.Trail.Terminal
import GMP.Panels.Cell

/-!
# Scalar correction of a trial row

The second raw name indexes its successor position in the lifting table.
A single interval test determines whether it lies inside the innermost
positive shell containing the trial. Zero is the no-correction sentinel.
-/

namespace GMP.Panels.Commit

open GMP.Cost GMP.Search GMP.Graphic GMP.Near.Fixed GMP.Trail GMP.Shell

def innermost (z : Library × ℕ) :=
  (Ancestry.raw z.1.1.2.2 z.2).smallest

def correction (z : Library × ℕ) : ℕ :=
  let w := (Probe.code z.1.1.1 z.2).2
  if isIn (z.1,w,innermost z) then position z.1 w else 0

def correctionCode : Formula Bit correction := by fixed_formula

abbrev Directory := Library × Array Meta
abbrev Route := ℕ × ℕ

/-- Two equal extra reads cancel over the binary field. -/
def route (z : Directory × Bool × ℕ) : Route :=
  let x := z.2.2
  let a := Meta.readAt z.1.2 x
  if z.2.1 then (x,x)
  else if a.kind = 3 then
    let y := correction (z.1.1,x/2)
    if y = 0 then (x,x) else (2*y + x%2,a.zeroId + x%2)
  else (x,x)

def routeCode : Formula Bit route := by fixed_formula

end GMP.Panels.Commit

