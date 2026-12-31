import NR53.ClusterKey
import NR53.Duel
import NR53.FanCost

/-! The same recursive procedure is used at all depths. Both columns
are read in full once, then beta advances by one position or waits
on a missed descent. Each returned path occupies one pair of cells
per layer. A disabled child takes constant time. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ladder
open UMP.Root UMP.Root.UnitStep UMP.Root.UnitStep.Stack
variable {F R J T S : Type} [Field F] [DecidableEq F]
  {X : Type} {I : Type*} {U : I → ℝ}

abbrev Slab (F : Type) := (ℕ × Mem Bool) × Bool × Buffered.Panel F
abbrev Shelf (F : Type) := Mem (Slab F)
abbrev Marks := Mem (Mem ℕ)
abbrev Picks := Mem (ℕ × ℕ)
abbrev Book := Marks × Picks
abbrev Reply := Bool × Book
abbrev Request (F : Type) := (Bool × ℕ × ℕ) × Shelf F × Book
abbrev Rays (F : Type) := (ℕ × Mem Bool) × Mem F × Mem F
abbrev Params (F : Type) := (Rays F × ℕ × ℕ) × ℕ × Shelf F
abbrev Walk := (ℕ × ℕ) × Paint × Reply
abbrev Trial (F : Type) := Params F × Walk

def column (v : Slab F) (i : ℕ) : Mem F :=
  if v.2.1 then Buffered.rowAt v.2.2 v.1.1 i else Buffered.colAt v.2.2 v.1.1 i

def rays (v : Slab F) (i j : ℕ) : Rays F := (v.1,column v i,column v j)

def incident (u : Rays F) (k : ℕ) :=
  u.1.2 k && (!(decide (u.2.1 k = 0)) || !(decide (u.2.2 k = 0)))

def cross (u : Rays F) (i j : ℕ) :=
  !(decide (u.2.1 i * u.2.2 j - u.2.1 j * u.2.2 i = 0))

def first (u : Rays F) := Buffered.Duel.seek u.1.1 (incident u)
def third (u : Rays F) := Buffered.Duel.seek u.1.1
  (fun j => u.1.2 j && cross u (first u) j)

def low (x : Request F) : Reply :=
  let u := (x.2.1 0).1.2
  (u x.1.2.1 && u x.1.2.2 && !(decide (x.1.2.1 = x.1.2.2)),x.2.2)

def prepare (s : Shelf F) (k : ℕ) (b : Book) (u : Rays F) (a g : ℕ) :
    ℕ × Trial F :=
  (if a < u.1.1 then 2*u.1.1+1 else 0, ((u,a,g),k,s),
    (0,u.1.1+1),beginPaint (b.1 k) a,false,b)

def enter (x : Request F) (k : ℕ) : ℕ × Trial F :=
  if x.1.1 then
    let u := rays (x.2.1 k) x.1.2.1 x.1.2.2
    prepare x.2.1 k x.2.2 u (first u) (third u)
  else
    prepare x.2.1 k x.2.2 ((0,fun _ => false),(fun _ => 0),fun _ => 0) 0 0

def choosePair (u : Rays F) (a g : ℕ) (z : Paint) (i : ℕ) :=
  if cross u a i then (a,i) else
    if key z a = key z g then (i,g) else (a,g)

def want (p : Params F) (w : Walk) :=
  let i := w.1.1
  let a := p.1.2.1
  let u := p.1.1
  decide (i < u.1.1) && decide (0 < w.1.2) && (!w.2.2.1) &&
    incident u i && !(decide (key w.2.1 i = key w.2.1 a))

def enabled (p : Params F) (w : Walk) :=
  want p w && (cross p.1.1 p.1.2.1 w.1.1 || decide (p.1.2.2 < p.1.1.1.1))

def pairAt (p : Params F) (w : Walk) :=
  choosePair p.1.1 p.1.2.1 p.1.2.2 w.2.1 w.1.1

def child (z : Trial F) : Request F :=
  ((enabled z.1 z.2,pairAt z.1 z.2),z.1.2.2,z.2.2.2.2)

def save (k : ℕ) (v : ℕ × ℕ) (b : Book) : Book := (b.1,store b.2 k v)

def respond (p : Params F) (w : Walk) (b : Reply) : Walk :=
  if enabled p w then
    let h := pairAt p w
    if b.1 then ((w.1.1,0),w.2.1,true,save p.2.1 h b.2)
    else ((w.1.1,w.1.2-1),joinPaint w.2.1 h.1 h.2,false,b.2)
  else
    if want p w then ((w.1.1,0),w.2)
    else ((w.1.1+1,w.1.2),w.2)

def close (k n : ℕ) (z : Paint) (r : Reply) : Reply :=
  (r.1,store r.2.1 k (tab 0 n (key z)),r.2.2)

def leave (t : Trial F) : Reply :=
  close t.1.2.1 t.1.1.1.1.1 t.2.2.1 t.2.2.2

def fare (x : Request F) (k : ℕ) : ℕ :=
  let v := x.2.1 k
  if x.1.1 then (v.1.1+1)*(v.2.2.1+1) else 1

def routine (F : Type) [Field F] [DecidableEq F] : FanFold (Request F) Reply (Trial F) :=
  ⟨low,fun t => enter t.1 t.2,child,fun r => (r.1.1,respond r.1.1 r.1.2 r.2),
    leave,fun t => fare t.1 t.2,fun t => t.1.1.1.1.1+1⟩

end NR53.Ladder
