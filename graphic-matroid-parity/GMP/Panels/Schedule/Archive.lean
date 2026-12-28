import GMP.Panels.Schedule.Products
import GMP.Panels.Schedule.Kernel
import GMP.Trail

namespace GMP.Panels.Kernel

open GMP.Cost GMP.Reduction.ArrayCode GMP.Search GMP.Shell


/-- Length, cap, regime and packing flag in that order. -/
abbrev Params := ℕ × ℕ × ℕ × Bool
abbrev Feed := (Params × Bool) × Stack.Mask × Frozen.Archive
abbrev Stamp := ℕ × ℕ × ℕ
abbrev Scope := Feed × Stamp

/-- Dimensions shared by layout, timing and stack setup. -/
def stamp (z : Feed) : Run Stamp :=
  Cost.bind (Cost.size z.2.2.positions) fun names =>
  Cost.bind (Cost.add z.2.2.round 1) fun height =>
  Cost.bind (Cost.mul 6 names) fun limit =>
  ret (names,height,limit)

theorem stamp_read : Expr Bit stamp := by certify_cost

theorem stamp_eq (z : Feed) :
    stamp z = ((z.2.2.positions.size,z.2.2.round+1,6*z.2.2.positions.size),6) := rfl

/-- A read-only input is retained even when the new tables are owned. -/
def extraCuts (x : Scope) : Run Ancestry.Input :=
  two (fun z => ret z.2.1)
    (fun z => duplicate Ancestry.Row.blank z.1.2.2.cuts) x

theorem extraCuts_checked : Checked Bit (fun x => keep x (extraCuts x)) := by
  apply two_checked
  · have mv : Move Bit (fun z : Scope => (z,z.2.1)) := by certify_cost
    exact Checked.value mv
  exact duplicate_checked Ancestry.Row.blank (by certify_cost) (by certify_cost)

def cutPanel (z : Ancestry.Input) : Run Ancestry.Charts :=
  let r := Ancestry.setup z
  (r.1.2,r.2)

theorem cutPanel_checked : Checked Bit cutPanel :=
  Checked.output Ancestry.setup_checked .snd

def render (z : Scope) := consume extraCuts cutPanel z

theorem render_checked : Checked Bit (fun z => keep z (render z)) :=
  consume_checked extraCuts_checked cutPanel_checked

end GMP.Panels.Kernel
