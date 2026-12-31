import NR53.HistoryEnd
import NR53.StackFold
import NR53.BisectCost
import NR53.Argmax
import NR53.SumCode

/-! An axis label is (birth, original address, inner end).
Birth zero is reserved for original terminals. Each recursive return
publishes a constant number of handles and one port update. -/
set_option autoImplicit false
namespace NR53.Phys.Roll
open Matrix Finset Skew Skew.Hubs Front
variable {F : Type} [Field F] {n : ℕ}

abbrev Layer (F : Type) := Data F × Mem ℤ × Mem (Pile F)
abbrev Page (F : Type) := Bool × ℕ × Layer F × Mem ℕ
abbrev File (F : Type) := ℕ × Mem ℤ × Mem ℕ × Mem (Page F)
abbrev Addr := ℕ × ℕ × Bool

def layer (z : Cabinet F) : Layer F := (z.1.1.1.1,z.1.1.1.2,z.2)
def active (x : Layer F) (i : ℕ) := decide (0 < (x.2.2 i).2.1)
def pick (x : Layer F) := largest (active x) (fun _ => 0) x.1.1.1
def pending (x : Layer F) := if x.1.1.1 = 0 then false else active x (pick x)
def pivot (x : Layer F) := x.1.2.1 (pick x)
def depth (x : Layer F) := totalN x.1.1.1 (fun i => (x.2.2 i).2.1)

def below (x : Layer F) (j : ℕ) : Layer F :=
  let g := fun i => x.1.2.1 i = j
  let t := (x.2.2 j).1
  let h := tab 0 x.1.1.1 fun i =>
    if g i then (Pile.top (x.2.2 i)).2.1 else x.1.2.1 i
  let p := tab 0 x.1.1.1 fun i =>
    if g i then x.2.1 i + adjust i j t else x.2.1 i
  let b := tab (blankPile F) x.1.1.1 fun i =>
    if g i then Pile.pop (x.2.2 i) else x.2.2 i
  ((x.1.1,h,x.1.2.2),p,b)

def down (x : Layer F) := below x (pivot x)

def ordinary (i : ℕ) : Addr := (0,i,false)

/-! Individual access to physical entries. There are three cases.
The inner end has its own saved row. The other entries come from
the unique level where the two anchors first meet. -/
def group (y : Page F) (i : ℕ) :=
  if y.1 then 0 else y.2.2.1.1.2.1 i
def inPiece (y : Page F) (i : ℕ) : Bool :=
  let x := y.2.2.1
  if y.1 then decide (x.2.1 i % 2 = 1) else decide (x.1.2.1 i = y.2.1)
def len (y : Page F) := if y.1 then 1 else (y.2.2.1.2.2 y.2.1).1
def sign (y : Page F) : ℤ :=
  if y.1 then 1 else if y.2.1 < y.2.2.1.1.1.2 then 1 else -1
def price (y : Page F) : ℤ :=
  if y.1 then -1 else y.2.2.1.2.1 y.2.1 - len y

def fee (f : File F) (x : Addr) : ℤ :=
  let y := f.2.2.2 x.1
  if x.1 = 0 then f.2.1 x.2.1 else
    if x.2.2 then -price y else price y + len y

def member (f : File F) (e : ℕ) (x : Addr) : Bool :=
  if x.1 < e then inPiece (f.2.2.2 e) x.2.1 else decide (x.1 = e) && x.2.2

def block (y : Page F) (i k : ℕ) : F :=
  let x := y.2.2.1
  if y.1 then edge x.1 i k else
    if inPiece y i && inPiece y k then edge (Pile.top (x.2.2 i)).2.2.2 i k else 0

def wire (y : Page F) (i : ℕ) : F :=
  if y.1 then 0 else if i = y.2.1 then 1 else
    if inPiece y i then (Pile.top (y.2.2.1.2.2 i)).2.2.1 else 0

def exposed (y : Page F) (x : Addr) : Bool := decide (y.2.2.2 x.2.1 = x.1)

def inner (f : File F) (x z : Addr) : F :=
  let y := f.2.2.2 x.1
  if z.2.2 then 0 else if x.1 = z.1 then -1 else
    if z.1 < x.1 then if exposed y z then wire y z.2.1 else 0 else 0

def outer (f : File F) (e : ℕ) (x z : Addr) : F :=
  let y := f.2.2.2 e
  if x.1 < e then if z.1 < e then
    if exposed y x && exposed y z then block y x.2.1 z.2.1 else 0 else 0 else 0

def test (f : File F) (i k t : ℕ) : Bool :=
  if t < f.1 then decide (group (f.2.2.2 (t+1)) i = group (f.2.2.2 (t+1)) k) else true

def meet (f : File F) (i k : ℕ) := Bisect.boundary (test f i k) f.1 + 1

def value (f : File F) (x z : Addr) : F :=
  if x.2.2 then inner f x z else if z.2.2 then -inner f z x else
    outer f (meet f x.2.1 z.2.1) x z

end NR53.Phys.Roll
