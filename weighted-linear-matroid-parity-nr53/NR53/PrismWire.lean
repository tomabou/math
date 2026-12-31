import NR53.ViewFrame
import NR53.Drive
import NR53.Fixed

/-! A residual per axis, one clock for all groups, and a signed intercept at each group suffice for a price lookup. Splitting the offset lets the reader use only addition and equality. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Scope
open Front
variable {F X : Type} [Field F] [DecidableEq F]

abbrev Tariff (F : Type) := ℤ × Mem ℤ × Mem ℕ × Mem (Front.Card F)

def neutral (F : Type) [Field F] : Tariff F :=
  (0,fun _ => 0,fun _ => 0,fun _ => zeroCard 0)

def adjustPair (z : Tariff F) (i : ℕ) : ℤ × ℤ :=
  let k := z.2.2.1 i
  let d := z.2.2.2 k
  let t := if d.1.2.1 = 0 then 0 else z.1
  let b := z.2.1 k
  let q := if d.1.2.2 then (b+t,0) else (b,t)
  if i = k then q else (q.2,q.1)

def assessed (z : Tariff F) (b : Mem ℤ) (i : ℕ) :=
  b i + ((adjustPair z i).1 - (adjustPair z i).2)

theorem basic_price (b : Mem ℤ) (i : ℕ) :
    assessed (neutral F) b i = b i := by
  simp [assessed,neutral,adjustPair,zeroCard]

theorem fixed_neutral : Fixed F (fun _ : X => neutral F) := by
  have i := Fixed.num (X:=X) (F:=F) 0
  have t := Fixed.int (X:=X) (F:=F) 0
  have h := (i.pair (i.pair (.bit false))).pair (i.pair (i.pair (.lit 0)))
  exact t.pair (t.empty.pair (i.empty.pair h.empty))

/-! A zero sum test at two quoted axes compiles to an ordinary chip. The reader performs no traversal of the group. -/
section
variable {p : ℕ → X → Tariff F} {i j : ℕ → X → ℕ} {b : ℕ → X → Mem ℤ}

theorem wire_adjustPair (c : Wire F p) (a : Wire F i) :
    Wire F (fun w x => adjustPair (p w x) (i w x)) := by
  have k := c.snd.snd.fst.get a
  have d := (c.snd.snd.snd.get k).fst.snd
  have t := (d.fst.eq (.num 0)).test (.int 0) c.fst
  have e := c.snd.fst.get k
  have q := d.snd.by_bool ((e.plus t).pair (.int 0)) (e.pair t)
  exact (a.eq k).test q (q.snd.pair q.fst)

theorem wire_assessed (c : Wire F p) (u : Wire F b) (a : Wire F i) (v : Wire F j) :
    Wire F (fun w x =>
      decide (assessed (p w x) (b w x) (i w x) + assessed (p w x) (b w x) (j w x) = 0)) := by
  have e := wire_adjustPair c a
  have f := wire_adjustPair c v
  convert (((u.get a).plus e.fst).plus ((u.get v).plus f.fst)).same
    (e.snd.plus f.snd) using 1
  funext w x
  apply decide_eq_decide.mpr
  unfold assessed
  omega

end

end NR53.Scope
