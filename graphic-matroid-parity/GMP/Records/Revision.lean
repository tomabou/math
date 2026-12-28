import GMP.Records.Routing

/-!
# The two physical records of an ordinary nontree row

In a record for a single path each endpoint is paired with
the station. Their two copies of the station cancel. Every
pairing of the four endpoints has the same total parity.
-/

namespace GMP.Records

open GMP.Queries.Digit (Bit)
open GMP.Cost GMP.Near.Fixed GMP.Tour GMP.Reduction.ArrayCode
open GMP.Queries GMP.Cords
open GMP.Queries.Anchor (Tuple tokens)
open GMP.Queries.Tracks (Pairs)
open GMP.Panels.Dispatch (Request Keys)
open GMP.Plugs (Record)

variable {i j n m c d k L : ℕ} {p q : Pairs} {v : Tracks.Rays}
  {a b : Bool} {pos rot : ℕ → ℕ} {G : Instance (Fin n) (Fin m)}
  {E W X Y Z U V : Type} {reader : E → Digit} {f : Digit}

open GMP.Panels.Short (Issue)
open GMP.Queries.Tracks (Badge)
abbrev Twin := Classes.Duo Badge

def limb (n a b : ℕ) : Pairs := ((a,n),b,n)

def arrange (z : ℕ × Bool × Bool × Pairs) : Pairs × Pairs :=
  let n := z.1
  let p := z.2.2.2
  if z.2.1 then
    if z.2.2.1 then (limb n p.1.1 p.2.2,limb n p.1.2 p.2.1)
    else (limb n p.1.1 p.2.1,limb n p.1.2 p.2.2)
  else (limb n p.1.1 p.1.2,limb n p.2.1 p.2.2)

def arrangeCode : Formula Bit arrange := by fixed_formula

abbrev Details := ℕ × ℕ × Badge

def stitch (z : Details × Bool × Bool) : Twin :=
  let n := z.1.1
  let c := z.1.2.1
  let row := z.1.2.2
  let slots := arrange (n,z.2.1,z.2.2,row.2.2)
  let i := 2*row.1 + z.2.1.toNat
  (c,(i,row.2.1,slots.1),i,row.2.1,slots.2)

def stitchCode : Formula Bit stitch := by fixed_formula [arrangeCode]

def initial (z : Details) : Twin :=
  let r := z.2.2
  let y := (2*r.1,r.2)
  if (z.2.1/2)%2 = 0 then (z.2.1,y,y)
  else stitch (z,false,false)

def initialCode : Formula Bit initial := by fixed_formula [stitchCode]

def details (z : (ℕ × Record) × ℕ) : Details :=
  (z.1.1,block (z.1.2.1,z.2),Cords.badge z)

def detailsCode : Formula Bit details := by fixed_formula [blockCode,badgeCode]

def deposit (z : (ℕ × Record) × ℕ) := initial (details z)
def depositCode : Formula Bit deposit := by fixed_formula [initialCode,detailsCode]

end GMP.Records

/-!
# Repairing one row from a comparison of two terminals

A hidden comparison (selector four) compares against the first
column. A two-column comparison uses both columns at the same date.
-/

namespace GMP.Records

open GMP.Queries.Digit (Bit)
open GMP.Cost GMP.Near.Fixed GMP.Tour GMP.Reduction.ArrayCode
open GMP.Queries GMP.Cords
open GMP.Queries.Anchor (Tuple tokens)
open GMP.Queries.Tracks (Pairs)
open GMP.Panels.Dispatch (Request Keys)
open GMP.Plugs (Record)

variable {i j n m c d k L : ℕ} {p q : Pairs} {v : Tracks.Rays}
  {a b : Bool} {pos rot : ℕ → ℕ} {G : Instance (Fin n) (Fin m)}
  {E W X Y Z U V : Type} {reader : E → Digit} {f : Digit}

open GMP.Panels.Short (Issue)
open GMP.Queries.Tracks (Badge)

abbrev Edit := Issue × Twin

def revision (z : Book × Issue) : Details × Ask :=
  let n := z.1.1
  let x := (n,z.1.2.2)
  let a := details (x,z.2.2.1)
  let p := a.2.2.2.2
  let r := ends (x,false,z.2.2.2.1)
  let t := ends (x,false,z.2.2.2.2.1)
  let s := z.2.2.2.2.2
  let code := if s = 4 then 0 else s
  (a,(n,limb n p.1.1 p.2.1),n,bundle (n,code,r,t))

def revisionCode : Formula Bit revision := by fixed_formula [detailsCode,endsCode,bundleCode]

def after (z : Details × Bool) := stitch (z.1,true,z.2)

def afterCode : Formula Bit after := by fixed_formula [stitchCode]

def correct (f : Digit) := done (record flag) afterCode.run f

theorem correct_checked (fetch : RankReader Bit reader) :
    Observes reader correct :=
  (flag_checked fetch).record.done afterCode.check

def find (z : Shelf × Edit) := ((tables z.1).2,z.2.1)

def obtainRow : Formula Bit (fun z => revision (find z)) :=
  Formula.focus (h := find) (by unfold find tables; certify_cost) revisionCode

def revise : Posts.Local Shelf Edit Twin :=
  ⟨run index obtainRow.run correct,(correct_checked index_checked).run obtainRow.check⟩

def repairCost (cap fixed check : ℕ) := cap + check + fixed + 3

theorem revised (cap : ∀ x, (revisionCode.run x).2 ≤ k)
    (fixed : ∀ x, (afterCode.run x).2 ≤ i)
    {y : Shelf} {t : Issue} {old : Twin} {d₀ : Details} {u : Ask}
    (eq : revision ((tables y).2,t) = (d₀,u))
    (ans : (flag (index y) u).1 = b ∧ (flag (index y) u).2 ≤ c) :
    Posts.Reads revise y (t,old) (stitch (d₀,true,b)) (repairCost k i c) := by
  have price := cap ((tables y).2,t)
  have goal := fixed (d₀,b)
  have fee := ans.2
  simp only [Posts.Reads,revise,run,obtainRow,Formula.focus,find,Cost.bind,revisionCode.value,eq,
    correct,done,record,ret,GMP.Reduction.ArrayCode.keep,ans.1,afterCode.value,after]
  constructor
  · trivial
  unfold repairCost
  omega

end GMP.Records
