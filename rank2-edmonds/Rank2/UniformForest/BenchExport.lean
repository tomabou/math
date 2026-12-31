import Rank2.UniformForest.BenchExtend
set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
open Epoch
variable {f : Rates} {j : Design m n p} {X : Assets f d m p} {s : Lane m p}
    {r₀ : Registers A s d n} {M : Meso.Delay.Handler m n p s.delay}

open Queue UniformDense
open scoped Classical


open OnlineRename Link
variable {e : Departure s} {D : Swing e} {H : Draft.Shape e.flight.ledger}


open OnlineSchedule OnlineAssets
namespace Handover
variable {B₀ : Berth m p} {q u : Thin.Choice (Fin p)} {l : Thin.Choice (Line m)}
    {g : Curtain D.Z (Swing.pivot s l)}

open Swing 
universe u₀
variable {ι : Type u₀} {α : Type 1} {V : ι → Wire} {z : α → ι}
    {R : Flow A V} {N : ℕ}


open Space
variable {r : Link A e d n} {w : Code A (Expansion.Columns m p)}
    {i : Code A (Supply e q u)} {y : Code A (Extended s.I (Line m) l)}
    {k : Code A (Cup.Pair n D.Z (pivot s l))} {o : Code A g.wire}



structure Baseline (r : Link A e d n) (w : Code A (Expansion.Columns m p))
    (i : Code A (Supply e q u)) (c a : ℕ) where
  files : Inspect.Files r.old c a
  parcel : EC r.parcel c a
  point : EC w c a
  supply : EC i c a

namespace Baseline

@[macro_inline] def pull {B : Wire} {z : Code B A}
    (t : Baseline r w i c a) (hz : EC z c b) :
    Baseline (r.pull z) (.seq z w) (.seq z i) c (b+a+1) :=
  ⟨t.files.pull hz,hz.seq t.parcel,hz.seq t.point,hz.seq t.supply⟩

@[macro_inline] def mono (t : Baseline r w i c a)
    {d h : ℕ} (hc : c ≤ d) (ha : a ≤ h) : Baseline r w i d h :=
  ⟨t.files.mono hc ha,t.parcel.mono hc ha,t.point.mono hc ha,t.supply.mono hc ha⟩

@[macro_inline] def exports (t : Baseline r w i c a)
    (hy : EC y c a) (hk : EC k c a) (ho : EC o c a) :
    Inspect.Files (D.layout r w i y k g o) c (a+12) := by
  let more := t.files.mono le_rfl (Nat.le_add_right a 12)
  refine ⟨more.grid, (t.parcel.seq EC.fst).mono le_rfl (by omega),
    (((t.parcel.seq EC.snd).seq EC.snd).seq EC.fst).mono le_rfl (by omega),
    (t.point.seq EC.fst).mono le_rfl (by omega),more.earlier,
    (t.point.seq EC.snd).mono le_rfl (by omega),?_,
    hy.mono le_rfl (by omega),(t.supply.seq EC.fst).mono le_rfl (by omega),
    more.old,more.baseR,hk.mono le_rfl (by omega),
    (t.supply.seq EC.snd).mono le_rfl (by omega),ho.mono le_rfl (by omega)⟩
  exact ((((t.parcel.seq EC.snd).seq EC.snd).seq EC.snd).seq EC.snd).mono le_rfl (by omega)
end Baseline

@[macro_inline] def draft (t : Bench s) : Drafted m p :=
  ⟨Guard.wrap s,Eq.mp (congrArg Bench (Guard.spec_wrap s).symm) t⟩

theorem draft_ok (t : Bench s) : (draft t).view = Scene.run s :=
  congrArg Scene.run (Guard.spec_wrap s)
@[macro_inline] def handoff {Q : Scene m p} {v : Code A (Scene.wire d n Q)}
    (z : Drafted m p) (h : Drafted.view z = Q) (w : EC v c a) :
    GF (.send (V:=Scene.wire (m:=m) (p:=p) d n) Q v) Drafted.view c (a+1) := by
  have H : Flow.send (V:=Scene.wire (m:=m) (p:=p) d n) Q v =
      Flow.send (V:=Scene.wire (m:=m) (p:=p) d n) (Drafted.view z)
        (Eq.mp (congrArg (fun i => Code A (Scene.wire d n i)) h.symm) v) := by
    subst Q
    rfl
  rw [H]
  exact GF.send z (Eq.mp
    (show EC v c a = EC
      (Eq.mp (congrArg (fun i => Code A (Scene.wire d n i)) h.symm) v) c a by
      subst Q; rfl) w)


abbrev loading (a : ℕ) := 14*(a+12)+13+1

@[macro_inline] def live (t : Baseline r w i c a) (hy : EC y c a)
    (hk : EC k c a) (ho : EC o c a) (z : Bench (D.lane q u l g)) :
    GF (D.showLive r w i y k g o) Drafted.view c (loading a) :=
  handoff (draft z) (draft_ok z) (t.exports hy hk ho).store

end Handover
end Rank2.UniformForest.Interior
