import NR53.LevelShown
import NR53.RollData

/-! Numeric records for direct expansion. A real leg stores the last wide record, exit depth and first visible depth. A head needs only its first visible depth. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Bands.Level.Print
open Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Packing
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} {x : Cabinet F} {i j k l : Fin n} {d e q b : ℕ}
  {z : Key n} {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
  {T : Board F (Fin n) E V} {D : Trail V} {g : E → Key n} {f r : E}
  {u v : V} {t m : ℕ} {root : Fin n → Fin n}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}

abbrev File (F : Type) := ℕ × Cabinet F × Index × Mem (ℕ × ℕ × ℕ) × Mem ℕ

def memo (x : Cabinet F) (a : Index) : File F :=
  (a.1+1,x,a,tab (0,0,0) (width x) (fun i =>
    (lowSlot x a i,latest x a i,lag a i (depth x i + 2))),
    tab 0 a.1 (fun q => lag a (a.2 q).2.2.2 (a.2 q).2.2.1))

def file (x : Cabinet F) : File F := memo x (directory x)

def pivot (f : File F) (q : ℕ) := (f.2.2.1.2 q).2.2.2
def first (f : File F) (q : ℕ) := (f.2.2.1.2 q).2.1
def last (f : File F) (q : ℕ) := (f.2.2.1.2 q).2.2.1
def wideId (f : File F) (i : ℕ) := (f.2.2.2.1 i).1
def limit (f : File F) (i : ℕ) := (f.2.2.2.1 i).2.1

def top (f : File F) (a : Roll.Addr) :=
  if a.1 = 0 then depth f.2.1 a.2.1 + 2 else last f (a.1-1)
def bottom (f : File F) (a : Roll.Addr) :=
  if a.1 = 0 then (f.2.2.2.1 a.2.1).2.2 else f.2.2.2.2 (a.1-1)

def showing (f : File F) (a : Roll.Addr) (b : ℕ) :=
  bottom f a ≤ b ∧ b < top f a

def shade (f : File F) (d : Bool) : Roll.Addr := (f.1,0,d)
def arm (f : File F) (e : ℕ) (d : Bool) : Roll.Addr :=
  if e+1 = f.1 then shade f d
  else (e+1,pivot f e,if pivot f e < count f.2.1 then d else !d)

def meet (f : File F) (i k : ℕ) :=
  if i < width f.2.1 then boundary f.2.1 i k else 0

def fee (f : File F) (a : Roll.Addr) : ℤ :=
  let i := a.2.1
  let e := a.1-1
  if a.1 = f.1 then if a.2.2 then 1 else 0 else
    if a.1 = 0 then amount f.2.1 i (limit f i) else
      if a.2.2 then -amount f.2.1 i (last f e)
      else amount f.2.1 i (first f e)

def len (f : File F) (e : ℕ) : ℕ :=
  (fee f (arm f e false) + fee f (arm f e true)).toNat

def member (f : File F) (e : ℕ) (a : Roll.Addr) : Bool :=
  if e+1 = a.1 then a.2.2 else
    if e+1 = f.1 then decide (f.2.1.1.1.1.2 a.2.1 % 2 = 1)
    else if a.1 = f.1 then false
    else decide (last f e ≤ meet f (pivot f e) a.2.1) &&
      (decide (a.1 = 0) || decide (last f e < top f a))

/-! One matrix entry in the compressed book. Distinct records are read by their numeric indices, including at opposite orientations. -/
def correction (f : File F) (i k b : ℕ) :=
  let q := wideId f k
  if limit f k = b ∧ b < last f q ∧ pivot f q < count f.2.1 ∧ i ≠ pivot f q then
    fund f.2.1 i (min b (first f q)) b * reading f.2.1 (pivot f q) k b
  else 0

def forward (f : File F) (a c : Roll.Addr) :=
  let i := a.2.1
  let k := c.2.1
  let b := meet f i k
  if 0 < b ∧ showing f a b ∧ showing f c b then
    reading f.2.1 i k b - correction f i k b
  else 0

def across (f : File F) (a c : Roll.Addr) : F :=
  if a.2.1 < count f.2.1 then
    if c.2.1 < count f.2.1 then 0 else forward f a c
  else if c.2.1 < count f.2.1 then -forward f c a else 0

def inward (f : File F) (a c : Roll.Addr) : F :=
  let q := a.1-1
  let k := c.2.1
  let b := min (last f q) (meet f a.2.1 k)
  if k = a.2.1 ∧ top f c = last f q then -1
  else if first f q < b ∧ showing f c b then
    (if k = a.2.1 then 1 else 0) + fund f.2.1 k (first f q) b
  else 0

def addRoot (f : File F) (a c : Roll.Addr) : F :=
  if showing f a 0 ∧ showing f c 0 then edge f.2.1.1.1.1.1 a.2.1 c.2.1 else 0

def contact (f : File F) (a c : Roll.Addr) :=
  if a.2.2 then if c.2.2 then 0 else inward f a c
  else if c.2.2 then -inward f c a else across f a c + addRoot f a c

def value (f : File F) (a c : Roll.Addr) : F :=
  if a.1 = f.1 then
    if c.1 = f.1 then
      if a.2.2 then (if c.2.2 then 0 else -1) else (if c.2.2 then 1 else 0)
    else 0
  else if c.1 = f.1 then 0 else contact f a c

end NR53.Phys.Bands.Level.Print
