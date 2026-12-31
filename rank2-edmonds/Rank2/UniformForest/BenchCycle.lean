import Rank2.UniformForest.BenchContrast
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
variable {F : Guard Rates} {J : Guard (Design m n p)}
set_option maxHeartbeats 860000
set_option maxRecDepth 15000

namespace Change
variable (q u : Thin.Choice (Fin p)) (l : Thin.Choice (Line m))
    (F : Guard Rates) (J : Guard (Design m n p))
    (o : Guard (Change A d m n p q u l))
    (v : Resident o.spec.s) (x : Locked o.spec.D.berth) (z₀ : Budget.Payment o.spec.D.H)
    (off : ℕ) (ho : off = o.spec.e.size)
    (b₀ : Baseline o.spec.r o.spec.w o.spec.i c a)
    (b₁ : EC o.spec.y c a)
    (h : Blueprint F.spec J.spec c t)
    (he : o.spec.s.delay+o.spec.e.size ≤ J.spec.block)
    (hc : tuning t a + 2*levels m ≤ c)
    (hc' : 4096 ≤ c)
    (hn : fuel m c ≤ N)


variable (j : SideIndex o.spec.e q u) (i : MainIndex o.spec.s l)
    (piv : Columns (pivot o.spec.s l))
    (h₀ : Fintype.card o.spec.s.I ≤ 4*J.spec.block)
    (h₁ : Fintype.card (SpaceIndex o.spec.s l) ≤ 4*J.spec.block)
    (hi : Function.Injective (pivot o.spec.s l))

@[noinline,nospecialize] def renewRun
    (w₀ : K → ℕ) (y : Storage A K) :=
  (renew (F:=F) (J:=J) q u l ⟨x,v,z₀,off,ho,i,j,piv⟩ b₀ b₁ h he h₀ h₁ hi hc hc' hn).run w₀ y

@[noinline,nospecialize] def renewGF :
    GF (.keep (o.spec.D.renew o.spec.r F.spec J.spec he l h₀ h₁)
      (o.spec.D.weave (o.spec.r.pull .fst) F.spec J.spec he (.seq .fst o.spec.w)
        (.seq .fst o.spec.i) (.seq .fst o.spec.y) .snd)) Drafted.view N (full m a t) where
  run w y := renewRun q u l F J o v x z₀ off ho b₀ b₁ h he hc hc' hn j i piv h₀ h₁ hi w y
  ok := (renew (F:=F) (J:=J) q u l ⟨x,v,z₀,off,ho,i,j,piv⟩ b₀ b₁ h he h₀ h₁ hi hc hc' hn).ok
  same := (renew (F:=F) (J:=J) q u l ⟨x,v,z₀,off,ho,i,j,piv⟩ b₀ b₁ h he h₀ h₁ hi hc hc' hn).same

end Change

end Handover
end Rank2.UniformForest.Interior
