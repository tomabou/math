import Rank2.UniformForest.BenchFace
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



open OnlineStrips
set_option maxHeartbeats 1050000
set_option maxRecDepth 14000

namespace Face
variable (q u : Thin.Choice (Fin p)) (l : Thin.Choice (Line m))
    (f : Guard Rates) (j : Guard (Design m n p))
    (o : Guard (Face A d m n p q u l))
    (v : Facing o.spec.D q u l) (b₀ : Baseline o.spec.r o.spec.w o.spec.i c a)
    (b₁ : EC o.spec.y c a) (b₂ : EC o.spec.k c a)
    (h : Blueprint f.spec j.spec c t)
    (he : o.spec.s.delay+o.spec.e.size ≤ j.spec.block)
    (hi : Function.Injective (pivot o.spec.s l))
    (hc : 15*a+5*t+2*levels m+2304 ≤ c)
    (hn : fuel m c ≤ N)

@[macro_inline] def showCase :
    GF (o.spec.D.weave o.spec.r f.spec j.spec he o.spec.w o.spec.i o.spec.y o.spec.k)
      Drafted.view N (exiting m a) := by
  have hc' : c ≤ N := by unfold fuel at hn;omega
  let x := patchEC v.origin.rows.toGirder h v.origin.depth v.width
    v.origin.held v.counted he l v.origin.ready
    v.origin.files.known.layout v.arrival.known.layout v.pivots
    b₀.parcel b₀.files.cloth b₀.files.main b₁
    (columns_count hi) (spanBound v.origin hi) hc
  exact GF.bind ((x.mono hn le_rfl).retain)
    (fun r => (close q u l o v b₀ b₁ b₂ r).mono hc' le_rfl)

@[noinline,nospecialize] def play
    (w : K → ℕ) (y : Storage A K) :=
  (showCase q u l f j o v b₀ b₁ b₂ h he hi hc hn).run w y

@[noinline,nospecialize] def compiled :
    GF (o.spec.D.weave o.spec.r f.spec j.spec he o.spec.w o.spec.i o.spec.y o.spec.k)
      Drafted.view N (exiting m a) where
  run w y := play q u l f j o v b₀ b₁ b₂ h he hi hc hn w y
  ok := (showCase q u l f j o v b₀ b₁ b₂ h he hi hc hn).ok
  same := (showCase q u l f j o v b₀ b₁ b₂ h he hi hc hn).same

end Face

variable {F : Guard Rates} {J : Guard (Design m n p)}

@[macro_inline] def connect (q u : Thin.Choice (Fin p)) (l : Thin.Choice (Line m))
    {i : Code A (Supply e q u)} {y : Code A (Extended s.I (Line m) l)}
    {k : Code A (Cup.Pair n D.Z (pivot s l))}
    (v : Facing D q u l) (b₀ : Baseline r w i c a)
    (b₁ : EC y c a) (b₂ : EC k c a)
    (h : Blueprint F.spec J.spec c t)
    (he : s.delay+e.size ≤ J.spec.block)
    (hi : Function.Injective (pivot s l))
    (hc : 15*a+5*t+2*levels m+2304 ≤ c)
    (hn : fuel m c ≤ N) :
    GF (D.weave r F.spec J.spec he w i y k)
      Drafted.view N (exiting m a) :=
  Guard.call (P:=fun x : Face A d m n p q u l =>
    Facing x.D q u l → Baseline x.r x.w x.i c a →
      EC x.y c a → EC x.k c a → Blueprint F.spec J.spec c t →
      ∀ he : x.s.delay+x.e.size ≤ J.spec.block, Function.Injective (pivot x.s l) →
      15*a+5*t+2*levels m+2304 ≤ c → fuel m c ≤ N →
      GF (x.D.weave x.r F.spec J.spec he x.w x.i x.y x.k) Drafted.view N (exiting m a))
    (Face.compiled q u l F J) ⟨s,e,D,r,w,i,y,k⟩ v b₀ b₁ b₂ h he hi hc hn

end Handover
end Rank2.UniformForest.Interior
