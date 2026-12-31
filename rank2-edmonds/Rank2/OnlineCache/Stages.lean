import Rank2.OnlineCache.WithKernel

/-! Entry points on the two terminal basis extensions and on the
simultaneous refresh of the primary matrices. The values controlling
the loop lengths are explicit integers in the calling state. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 32768
namespace Rank2.OnlineCache
open Online Forest Forest.Epoch UniformForest UniformForest.Queue
open Meso Meso.Delay Internal
variable {m p n a s d b k t c h w H : ℕ} {I J T : Type} {A B : Wire}
    {Y Z : Memory m p}

open OnlineDelay OnlineSchedule Forest.Epoch.Link
variable {f : Rates} {j : Design m n p} {s : Lane m p} {e : Departure s}
    {r : Link A e d n} {q : Forest.Thin.Choice (Fin p)} {D : Swing e}

@[macro_inline] def service (z : Blueprint f j c t) (v : ℕ) (hv : v = a)
    (ha : a ≤ j.block) : Access (f.device j a ha) c t := by
  subst a
  exact z.access v ha

@[macro_inline] def firstRowsEC (z : Blueprint f j c t)
    (off l : ℕ) (ho : off=s.delay) (hl : l=e.size)
    (he : s.delay+e.size ≤ j.block) (q : Forest.Thin.Choice (Fin p))
    (hi : Fintype.card s.J ≤ 8*j.block) (hq : Fintype.card (First e q) ≤ 8*j.block)
    (v : Source s.r) (u : EC r.parcel c b) (w : EC r.old.right c b) (hc : 4096 ≤ c) :
    EC (firstRows r f j he q hi hq) c (b+b+b+t+2096) := by
  let o := service z (off+l) (congrArg₂ (·+·) ho hl) he
  let m := firstKernel j.room e.size_le q hi hq z.chips z.hx o v z.step l z.hstep hl hc
  let f₀ := (u.seq EC.snd).seq EC.fst
  let a₀ := ((u.seq EC.snd).seq EC.snd).seq EC.fst
  exact ((a₀.pair (f₀.pair w)).seq m).mono le_rfl (by omega)

@[macro_inline] def moreEC (z : Blueprint f j c t)
    (off l : ℕ) (ho : off=s.delay) (hl : l=e.size)
    (he : s.delay+e.size ≤ j.block) (q h : Forest.Thin.Choice (Fin p))
    (v : Source s.r) (u : EC r.parcel c b) {w : Code A (Top e q)} (a : EC w c b)
    (hc : 4096 ≤ c) : EC (more r f j he w h) c (b+b+t+544) := by
  let o := service z (off+l) (congrArg₂ (·+·) ho hl) he
  let k := readTwo o v q h hc
  let a₀ := ((u.seq EC.snd).seq EC.snd).seq EC.fst
  exact ((a₀.pair (a.seq EC.snd)).seq k).mono le_rfl (by omega)

@[macro_inline] def renewEC (z : Blueprint f j c t)
    (off l : ℕ) (ho : off=s.delay) (hl : l=e.size)
    (he : s.delay+e.size ≤ j.block) (q : Forest.Thin.Choice (Line m))
    (hi : Fintype.card s.I ≤ 4*j.block) (hq : Fintype.card (Swing.SpaceIndex s q) ≤ 4*j.block)
    (y : Queue.Layout s.Y) (x : Queue.Layout D.Z) (v : Source s.e)
    (u : EC r.parcel c b) (w : EC r.old.cache c b) (hc : 4096 ≤ c) :
    EC (D.renew r f j he q hi hq) c (b+b+b+2*t+4200) := by
  let o := service z (off+l) (congrArg₂ (·+·) ho hl) he
  let m := mainKernel j.room e.size_le q hi hq z.chips z.hx o y x v z.step l z.hstep hl hc
  let f₀ := (u.seq EC.snd).seq EC.fst
  let a₀ := ((u.seq EC.snd).seq EC.snd).seq EC.fst
  exact ((a₀.pair (f₀.pair w)).seq m).mono le_rfl (by omega)

end Rank2.OnlineCache
