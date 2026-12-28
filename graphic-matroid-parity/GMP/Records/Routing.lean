import GMP.Records.Virtual
import GMP.Queries.Posts.Short
import GMP.Tour.History.Snapshot

/-!
# The local reader of a rank registry

Each call uses one date. The console and both numerical tables
are returned to the caller unchanged.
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

abbrev Shelf := Tracks.StoreOf Tables

def tables (y : Shelf) : Tables := y.2.1.2
def index (y : Shelf) := Tour.History.current y.2.2

theorem index_checked : RankReader Bit index := by
  have mv : Move Bit (fun z : Shelf × ℕ =>
      ((z.1.1,z.1.2.1),z.1.2.2,z.2)) := by certify_cost
  have back : Move Bit (fun z :
      ((Schedule.Packet × ℕ) × (Array ℕ × Tables)) × (Tour.History.Data × ℕ) × ℕ =>
      (((z.1.1,z.1.2,z.2.1.1),z.2.1.2),z.2.2)) := by certify_cost
  exact .input mv (.output (.frame Tour.History.checkedCurrent) back)

abbrev Payload := ℕ × (Rays.Order × Rays.Order) × Ask

def reported (z : ℕ × (Bit × Bit) × Bool) : Run Posts.Data :=
  ret (z.1,z.2.1,z.2.2,false)

def report (f : Digit) : Payload → Run Posts.Data :=
  done (record (join (join Rays.evaluate Rays.evaluate) flag)) reported f

theorem report_checked (fetch : RankReader Bit reader) :
    Observes reader report := by
  have a : Observes reader Rays.evaluate := Rays.evaluate_checked fetch
  have out : Expr Bit reported := by certify_cost
  exact (((a.join a).join (flag_checked fetch)).record).done out

abbrev Crossing := Request × Tracks.Badge

def prepare (z : ℕ × Tables × Crossing) : Payload :=
  let y := z.2.1
  let a := z.2.2.1.1
  let r := z.2.2.2
  let i := r.1 / z.1
  let n := y.2.1
  let p := ends ((n,y.2.2.2),false,a.2.1)
  (i,(order (y,a.2.1,i),order (y,a.2.2,i)),(n,r.2.2),n,p,Cords.empty n)

def prepareCode : Formula Bit prepare := by
  fixed_formula [orderCode,endsCode]

end GMP.Records

/-!
# Cost of a local report

The slot number is divided by two for the mutable two-slot encoding
and by one for an immutable label.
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

variable {y : Shelf} {z : Crossing} {T : Tables}
  {r s : Rays.Order} {u : Ask} {l : ℕ} {x w : Bit}

def consult (d : ℕ) (z : Shelf × Crossing) :=
  prepareCode.run (d,tables z.1,z.2)

theorem consult_checked (d : ℕ) : Expr Bit (consult d) := by
  have proj : View Bit (fun z : Shelf × Crossing => (d,tables z.1,z.2)) := by
    unfold tables
    certify_cost
  have use := prepareCode.check.input proj
  exact use

def decode (d : ℕ) : Posts.Decode Tracks.Badge Shelf :=
  ⟨run index (consult d) report,(report_checked index_checked).run (consult_checked d)⟩

def reportCost (plan entry check : ℕ) := plan + 2*entry + check + 7

theorem decoded (cap : ∀ x, (prepareCode.run x).2 ≤ k)
    (eq : prepare (l,tables y,z) = (i,(r,s),u))
    (left : (Rays.evaluate (index y) r).1 = x ∧ (Rays.evaluate (index y) r).2 ≤ c)
    (right : (Rays.evaluate (index y) s).1 = w ∧ (Rays.evaluate (index y) s).2 ≤ c)
    (found : (flag (index y) u).1 = b ∧ (flag (index y) u).2 ≤ d) :
    Posts.Reads (decode l) y z (i,(x,w),b,false) (reportCost k c d) := by
  have lim := cap (l,tables y,z)
  have l₁ := left.2
  have l₂ := right.2
  have l₃ := found.2
  simp only [Posts.Reads,decode,run,consult,Cost.bind,prepareCode.value,eq,report,done,
    record,join,reported,ret,GMP.Reduction.ArrayCode.keep,left.1,right.1,found.1]
  exact ⟨True.intro,by unfold reportCost; omega⟩

def computed {g : E × X → Y} (p : Formula Bit g) : Posts.Local E X Y :=
  ⟨fun z => GMP.Reduction.ArrayCode.keep z.1 (Cost.bind (p.run z) ret),
    checkedKeepMove (checkedKeepValue p.check) (by certify_cost)⟩

theorem computed_reads {g : E × X → Y} (p : Formula Bit g) (cap : ∀ x, (p.run x).2 ≤ k)
    (y : E) (a : X) : Posts.Reads (computed p) y a (g (y,a)) (k+1) :=
  ⟨congrArg (Prod.mk y) (p.value (y,a)),Nat.add_le_add_right (cap (y,a)) 1⟩

end GMP.Records

/-!
# Selecting the kind of a short search

Tag one is a private entrance. Tag two is an ordinary column
whose partner forces the search to leave its own shell.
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

def kindOf (z : Bands.Slip × Bands.Slip) : ℕ :=
  if z.1.2.2 then 1 else if Bands.forces z then 2 else 0

def kindCode : Formula Bit kindOf := by fixed_formula

def tag (z : Bands.Slip × Bands.Slip) := (kindOf z,kindOf (z.2,z.1))

def tagCode : Formula Bit tag := by fixed_formula [kindCode]

def requestCode : Formula Bit (fun z : Tables × Tracks.Probe => Cords.ask (z.1.2,z.2)) :=
  Formula.focus (h := fun z : Tables × Tracks.Probe => (z.1.2,z.2)) (by certify_cost) askCode

def source (_cap : ∀ x, (requestCode.run x).2 ≤ c) : Tracks.Source Tables where
  run := (computed requestCode).run
  checked := (computed requestCode).checked
  rate _ := c+1
  poly := .const _

theorem source_spec {T : Tables} {w : Tracks.Probe} (cap : ∀ x, (requestCode.run x).2 ≤ c) :
    Ranks.Port.result ((source cap).run (T,w)) T (Cords.ask (T.2,w)) ((source cap).rate k) :=
  computed_reads requestCode cap T w

def switch (z : Shelf × Keys) := ((tables z.1).2.2.2.1,z.2)

def routeCode : Formula Bit (fun z => Cords.classify (switch z)) :=
  Formula.focus (h := switch) (by unfold switch tables; certify_cost) Cords.classifyCode

def choice (z : Shelf × Keys) := tag (Cords.pair (switch z))

def choiceCode : Formula Bit choice := by
  fixed_formula [tagCode,Cords.pairCode]

end GMP.Records
