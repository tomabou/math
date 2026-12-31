import Rank2.UniformForest.Resident
import Rank2.UniformForest.Landing
import Rank2.OnlineAssets.Program
import Rank2.OnlineSchedule.Blueprint
import Rank2.UniformForest.BudgetPermit

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace Rank2.OnlinePost
open Forest Forest.Epoch Forest.Circuit Online OnlineAssets OnlineSchedule
open UniformForest UniformForest.Interior
open scoped Classical

variable {n p m b k c t a d N l u w : ℕ} {A B : Wire}
    {f : Rates} {j : Design m n p} {X : Assets f d m p}
    {s : Lane m p} {e : Departure s} {r : Link A e d n}
    {q o : Thin.Choice (Fin p)}

/-- Runtime code parameters. None of the sizes below is inferred from
a finite type or support. -/
structure Trip (e : Departure s) where
  crew : Resident s
  size : ℕ
  acquired : size = e.size
  mail : Exterior.Mail m p
  posted : Exterior.Holds e.flight.ledger mail
  law : Exterior.Law e.flight.ledger
  changed : Queue.Flags s.Y e.flight.changes

@[macro_inline] def prepare (v : Resident s) (x : Movement s) : Trip x.view :=
  ⟨v,x.road.size,x.fits.card,x.mail,x.holds,⟨x.legal.1,x.legal.2⟩,x.changes⟩

structure Files (r : Link A e d n) (c a : ℕ) where
  old : Inspect.Files r.old c a
  parcel : EC r.parcel c a

namespace Files

@[macro_inline] def pull {g : Code B A} (x : Files r c a) (y : EC g c b) :
    Files (r.pull g) c (b+a+1) := ⟨x.old.pull y,y.seq x.parcel⟩

@[macro_inline] def mono (x : Files r c a) (hc : c ≤ N) (ha : a ≤ b) :
    Files r N b := ⟨x.old.mono hc ha,x.parcel.mono hc ha⟩

@[macro_inline] def center (x : Files r c a) : EC r.center c (a+2) :=
  x.parcel.seq EC.fst
@[macro_inline] def factor (x : Files r c a) : EC r.factor c (a+4) :=
  (x.parcel.seq EC.snd).seq EC.fst
@[macro_inline] def held (x : Files r c a) : EC r.held c (a+6) :=
  ((x.parcel.seq EC.snd).seq EC.snd).seq EC.fst
@[macro_inline] def images (x : Files r c a) : EC r.images c (a+6) :=
  ((x.parcel.seq EC.snd).seq EC.snd).seq EC.snd
@[macro_inline] def live (x : Files r c a) : EC r.live c (a+8) :=
  x.images.seq EC.fst
@[macro_inline] def incoming (x : Files r c a) : EC r.incoming c (a+10) :=
  ((x.factor.seq EC.snd).seq EC.snd).seq EC.snd

@[macro_inline] def bundle (x : Files r c a) :
    EC (.pair r.held (.pair r.center r.images)) c (3*a+16) :=
  (x.held.pair (x.center.pair x.images)).up (by omega)

@[macro_inline] def raw {g : Code A (Meso.Tables n p m)}
    (x : Files r c a) (y : EC g c b) :
    EC (Link.raw r g) c (4*a+2*b+15) :=
  (x.old.grid.pair (x.center.pair (((y.seq EC.snd).seq EC.fst).pair
    (((y.seq EC.snd).seq EC.snd).pair (x.old.probe.pair x.old.earlier))))).up (by omega)

@[macro_inline] def repack {g : Code A (Meso.Tables n p m)}
    {y : Code A (Expansion.Columns m p)}
    (x : Files r c a) (z : EC g c b) (v : EC y c w) :
    EC (Link.repack r g y) c (2*a+b+w+5) :=
  (x.old.grid.pair (x.center.pair (z.pair v))).up (by omega)

@[macro_inline] def dense (x : Files r c a) (v : Trip e)
    (z : Blueprint f j c t) (hb : s.delay ≤ j.block) :
    EC (Link.dense f j r hb) c (a+6+t+1) := by
  let u := v.crew.depth + v.size
  have h : u = s.delay+e.size := congrArg₂ (· + ·) v.crew.held v.acquired
  have hk : v.size ≤ m := v.acquired.trans_le e.size_le
  have ha : u ≤ j.block+v.size := Nat.add_le_add_right (v.crew.held.trans_le hb) _
  have hh := z.full v.size u hk ha
  have he : ∀ (k l : ℕ) (hk : k ≤ m) (hl : l ≤ j.block+k), k=e.size →
      l=s.delay+e.size → EC (f.full j hk hl) c t →
      EC (f.full j e.size_le (Nat.add_le_add_right hb e.size)) c t := by
    rintro k l _ _ he hl
    subst k l
    exact id
  exact x.held.seq (he _ _ hk ha v.acquired h hh)

@[macro_inline] def device (v : Trip e)
    (z : Blueprint f j c t) (he : s.delay+e.size ≤ j.block) :
    OnlineDelay.Access (f.device j _ he) c t := by
  let u := v.crew.depth + v.size
  have h : u = s.delay+e.size := congrArg₂ (· + ·) v.crew.held v.acquired
  exact Eq.mp (congrArg (fun i : {k // k ≤ j.block} =>
    OnlineDelay.Access (f.device j i.val i.property) c t)
    (Subtype.ext (p:=fun k => k ≤ j.block) (a1:=⟨u,h.trans_le he⟩) (a2:=⟨_,he⟩) h)) (z.access u (h.trans_le he))

end Files
end Rank2.OnlinePost
