import NR53.Buckets
import NR53.Amortized

/-! Array implementation of the static bipartite scan.
Indices below m are rows. The rectangular array stores the rows of
the alternating form, including their zero row-by-row block. -/
set_option autoImplicit false
namespace NR53.Front
section
variable {F : Type} [Field F] [DecidableEq F]

/-- Total size, row count, hub of each axis, row table, input. -/
abbrev Data (F : Type) := (ℕ × ℕ) × Mem ℕ × Mem (Mem F) × Mem F
/-- Occupied flag, second index, scalar to subtract. -/
abbrev Book (F : Type) := Mem (Bool × ℕ × F)
/-- Passive index, age, wide flag, sparse direction of the parent.
Age 0 means untouched, age 1 denotes the initial source. -/
abbrev Card (F : Type) := (ℕ × ℕ × Bool) × ℕ × ℕ × F
/-- Directions, row pointers by hub (encoded as 1+j), group records. -/
abbrev Desk (F : Type) := Book F × Mem ℕ × Mem (Card F)

def edge (x : Data F) (i j : ℕ) : F :=
  if i < x.1.2 then x.2.2.1 i j else
  if j < x.1.2 then 0 - x.2.2.1 j i else 0

def row (x : Data F) (v : ℕ × ℕ × F) (j : ℕ) : F :=
  edge x j v.1 - v.2.2 * edge x j v.2.1

def read (x : Data F) (t : Card F) (j : ℕ) : F :=
  if t.1.2.1 = 0 then 0 else if t.1.2.1 = 1 then x.2.2.2 j else row x t.2 j

def slot (link : Mem ℕ) (h : ℕ) := if link h = 0 then h else link h - 1
def lookup (x : Data F) (a : Desk F) (i : ℕ) := a.2.2 (slot a.2.1 (x.2.1 i))

def eligible (x : Data F) (a : Desk F) (i : ℕ) : Bool :=
  let t := lookup x a i
  !(a.1 i).1 && !(decide (t.1.2.1 = 0)) &&
    (if t.1.2.2 then !(decide (i = t.1.1)) else decide (i = x.2.1 i))

def post (x : Data F) (a : Desk F) (i : ℕ) : Book F :=
  let t := lookup x a i
  store a.1 i (true,t.1.1,read x t i / read x t t.1.1)

def width (x : Data F) (i : ℕ) := if i < x.1.2 then x.1.1 else x.1.2
def zeroCard (h : ℕ) : Card F := ((h,0,false),0,0,0)

def light (x : Data F) (hits : Mem ℕ) (n : ℕ) (v : ℕ × ℕ × F)
    (h : ℕ) (c : Card F) : Card F :=
  if c.1.2.1 = 0 then
    if hits h = 0 then c else
      let wide := if n = 1 then !(decide (x.2.2.2 h = 0)) else !(decide (row x v h = 0))
      ((if wide then h else hits h - 1,n,wide),v)
  else c

def setup (x : Data F) : Desk F :=
  let hits := bucket x.2.1 (fun i => !(decide (x.2.2.2 i = 0))) x.1.1
  (fun _ => (false,0,0),bucket x.2.1 (fun _ => true) x.1.2,
    tab (zeroCard 0) x.1.1 (fun i =>
      light x hits 1 (0,0,0) (x.2.1 i) (zeroCard (x.2.1 i))))

/-- A single inspection with its clock and requested index. -/
abbrev Job (F : Type) := (Data F × Desk F) × ℕ × ℕ
def point (z : Job F) := z.2.2
def size (z : Job F) := width z.1.1 (point z)
def book (z : Job F) := post z.1.1 z.1.2 (point z)
def origin (z : Job F) := (point z,(book z (point z)).2)
def signal (z : Job F) := row z.1.1 (origin z)
def atOld (z : Job F) := lookup z.1.1 z.1.2
def key (z : Job F) (j : ℕ) := (atOld z j).1.1

def collides (z : Job F) (j : ℕ) : Bool :=
  let b := book z j
  b.1 && !(decide (key z j = key z (point z))) &&
    !(decide (signal z j - b.2.2 * signal z b.2.1 = 0))

def priority (z : Job F) (j : ℕ) := (0:ℤ) - ((atOld z j).1.2.1:ℤ)
def best (z : Job F) := largest (collides z) (priority z) (size z)
def marks (z : Job F) := bucket (key z) (collides z) (size z)
def lights (z : Job F) :=
  bucket z.1.1.2.1 (fun i => !(decide (signal z i = 0))) (size z)

abbrev Info := ℕ × Mem ℕ × Mem ℕ
def info (z : Job F) : Info := (best z,marks z,lights z)
def existsHit (z : Job F) (b : Info) := decide (b.1 < size z) && collides z b.1
def choose (z : Job F) (b : Info) :=
  if existsHit z b then
    if (atOld z b.1).1.2.1 < (atOld z (point z)).1.2.1 then b.1 else point z
  else point z
def member (z : Job F) (b : Info) (j : ℕ) :=
  existsHit z b && (decide (key z j = key z (point z)) || !(decide (b.2.1 (key z j) = 0)))
def combine (z : Job F) (b : Info) (j : ℕ) : Card F :=
  let c := atOld z (choose z b)
  if member z b j then ((c.1.1,c.1.2.1,true),c.2) else atOld z j
def recolor (z : Job F) (b : Info) (j : ℕ) : Card F :=
  light z.1.1 b.2.2 z.2.1 (origin z) (z.1.1.2.1 j) (combine z b j)

def moveLink (z : Job F) (b : Info) (j : ℕ) :=
  if member z b j then point z + 1 else z.1.2.2.1 j

def pointers (z : Job F) (b : Info) : Mem ℕ :=
  let a := z.1.2.2.1
  if point z < z.1.1.1.2 then paint a (moveLink z b) (size z) else
    if existsHit z b then store a (z.1.1.2.1 (point z)) (b.1+1) else a

def write (z : Job F) (b : Info) : Desk F :=
  (book z,pointers z b,paint z.1.2.2.2 (recolor z b) (size z))

def visit (z : Job F) : Desk F :=
  if eligible z.1.1 z.1.2 (point z) then write z (info z) else z.1.2
def jobs (x : Data F) (i : ℕ) (a : Desk F) : Job F := ((x,a),2+i,i%x.1.1)
def course (x : Data F) := scan (setup x) (fun i a => visit (jobs x i a))
def count (x : Data F) := (3*x.1.2+1)*(x.1.1+x.1.1)
def scanAll (x : Data F) := course x (count x)

end

/-! Scalar operations of the scan. Reading a contact between two
issued directions uses at most four entries of the input form. -/
section
variable {F X : Type} [Field F] [DecidableEq F]
  {x : X → Data F} {a : X → Desk F} {i j : X → ℕ} {z : X → Job F}
  {v : X → ℕ × ℕ × F} {t : X → Card F}

theorem edge_cost (d : Fixed F x) (u : Fixed F i) (h : Fixed F j) :
    Fixed F (fun k => edge (x k) (i k) (j k)) :=
  .by_test (u.lt d.fst.snd) ((d.snd.snd.fst.get u).get h)
    (.by_test (h.lt d.fst.snd) ((Fixed.lit 0).sub ((d.snd.snd.fst.get h).get u)) (.lit 0))

theorem row_cost (d : Fixed F x) (b : Fixed F v) (h : Fixed F j) :
    Fixed F (fun k => row (x k) (v k) (j k)) :=
  (edge_cost d h b.fst).sub (b.snd.snd.mul (edge_cost d h b.snd.fst))

theorem read_cost (d : Fixed F x) (b : Fixed F t) (h : Fixed F j) :
    Fixed F (fun k => read (x k) (t k) (j k)) :=
  .by_test (b.fst.snd.fst.eq (.num 0)) (.lit 0)
    (.by_test (b.fst.snd.fst.eq (.num 1)) (d.snd.snd.snd.get h) (row_cost d b.snd h))

theorem lookup_cost (d : Fixed F x) (q : Fixed F a) (u : Fixed F i) :
    Fixed F (fun k => lookup (x k) (a k) (i k)) := by
  have h := d.snd.fst.get u
  have b := q.snd.fst.get h
  exact q.snd.snd.get (.by_test (b.eq (.num 0)) h (b.dec (.num 1)))

theorem eligible_cost (d : Fixed F x) (q : Fixed F a) (u : Fixed F i) :
    Fixed F (fun k => eligible (x k) (a k) (i k)) := by
  have t := lookup_cost d q u
  exact (((q.fst.get u).fst.neg).both (t.fst.snd.fst.eq (.num 0)).neg).both
    (t.fst.snd.snd.branch (u.eq t.fst.fst).neg (u.eq (d.snd.fst.get u)))

theorem book_cost (b : Fixed F z) : Fixed F (fun k => book (z k)) := by
  have d := b.fst.fst
  have u := b.snd.snd
  have t := lookup_cost d b.fst.snd u
  exact b.fst.snd.fst.put u ((Fixed.bit true).pair (t.fst.fst.pair
    ((read_cost d t u).div (read_cost d t t.fst.fst))))

theorem size_cost (b : Fixed F z) : Fixed F (fun k => size (z k)) :=
  .by_test (b.snd.snd.lt b.fst.fst.fst.snd) b.fst.fst.fst.fst b.fst.fst.fst.snd

theorem origin_cost (b : Fixed F z) : Fixed F (fun k => origin (z k)) :=
  b.snd.snd.pair ((book_cost b).get b.snd.snd).snd

theorem signal_cost (b : Fixed F z) (h : Fixed F j) :
    Fixed F (fun k => signal (z k) (j k)) := row_cost b.fst.fst (origin_cost b) h

theorem old_cost (b : Fixed F z) (h : Fixed F j) :
    Fixed F (fun k => atOld (z k) (j k)) := lookup_cost b.fst.fst b.fst.snd h

theorem collides_cost (b : Fixed F z) (h : Fixed F j) :
    Fixed F (fun k => collides (z k) (j k)) := by
  have m := (book_cost b).get h
  have p := ((old_cost b h).fst.fst.eq (old_cost b b.snd.snd).fst.fst).neg
  have e := (signal_cost b h).sub (m.snd.snd.mul (signal_cost b m.snd.fst))
  exact (m.fst.both p).both e.isZero.neg

theorem light_cost {l : X → Mem ℕ} (d : Fixed F x) (a : Fixed F l)
    (n : Fixed F i) (b : Fixed F v) (h : Fixed F j) (c : Fixed F t) :
    Fixed F (fun k => light (x k) (l k) (i k) (v k) (j k) (t k)) := by
  have w := Fixed.by_test (n.eq (.num 1)) (d.snd.snd.snd.get h).isZero.neg
    (row_cost d b h).isZero.neg
  have r := ((w.branch h ((a.get h).dec (.num 1))).pair (n.pair w)).pair b
  exact .by_test (c.fst.snd.fst.eq (.num 0))
    (.by_test ((a.get h).eq (.num 0)) c r) c

end

end NR53.Front
