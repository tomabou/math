import Rank2.OnlineStrips.Girder
import Rank2.OnlineCache.Stages
import Rank2.Forest.CoverMain

/-! Epoch interface for supplementary columns. The delayed core
accessor supplies any fresh cells outside the old directory. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 32768
namespace Rank2.OnlineStrips
open Online Forest Forest.Epoch UniformForest UniformForest.Queue
open Forest.Space Meso Meso.Delay Internal OnlineSchedule Epoch.Swing Epoch.Link
variable {m p n a d b t c h w : ℕ} {A B : Wire}
    {f : Rates} {j : Design m n p} {s : Lane m p} {e : Departure s}
    {r : Link A e d n} {D : Swing e}

@[macro_inline] def patchEC (g : Girder s.I s.keyI) (z : Blueprint f j c t)
    (off a : ℕ) (ho : off=s.delay) (ha : a=e.size)
    (he : s.delay+e.size ≤ j.block) (l : Forest.Thin.Choice (Line m))
    (v : Ready s.cover) (x : Queue.Layout s.Y) (y : Queue.Layout D.Z)
    (k : Columns (pivot s l)) (u : EC r.parcel c b)
    (w : EC r.old.cloth c b) (q : EC r.old.main c b)
    {next : Code A (Extended s.I (Line m) l)} (hnext : EC next c b)
    (hrows : Fintype.card (SpaceIndex s l) ≤ 2*m)
    (hspan : Address.span (SpaceIndex s l) ≤ 16*(m+1))
    (hc : 15*b+5*t+2*levels m+2304 ≤ c) :
    FF' (D.patch r f j he l next) (resume (A:=A))
      (fuel m c) 2048 := by
  let o := OnlineCache.service z (off+a) (congrArg₂ (·+·) ho ha) he
  let f₀ := (u.seq EC.snd).seq EC.fst
  let a₀ := ((u.seq EC.snd).seq EC.snd).seq EC.fst
  let y₀ := u.seq EC.fst
  let e₀ := ((u.seq EC.snd).seq EC.snd).seq EC.snd
  let p₀ := a₀.pair (y₀.pair e₀)

  let a₁ := (f₀.seq EC.snd).seq EC.fst
  let a₂ := ((f₀.seq EC.snd).seq EC.snd).seq EC.fst
  unfold Swing.patch
  rw [← z.hsingle]
  exact runFeed (z:=(⟨s.Y,D.Z,s.e,l.2,D.share l,s.cover,
      r.old.cloth,r.old.main,next,coreMap r,
      wMap r,(r.task f j he).core⟩ : Port A m p l.1 e.size s.I)) (b:=3*b+t+32) (c:=c) g a ha
    ⟨v,x,y,k,
      w.mono le_rfl (by omega),q.mono le_rfl (by omega),
      hnext.mono le_rfl (by omega),
      a₁.mono le_rfl (by omega),a₂.mono le_rfl (by omega),
      (fun i j => (p₀.seq (o.base.slot (.core i j))).mono le_rfl (by omega)),
      hrows,hspan,by omega⟩ z.single
end Rank2.OnlineStrips
