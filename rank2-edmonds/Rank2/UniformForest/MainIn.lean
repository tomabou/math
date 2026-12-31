import Rank2.UniformForest.MainAugment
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
set_option maxHeartbeats 1000000
set_option maxRecDepth 24000
namespace Main


structure Incoming (A : Wire) (d m n p : ℕ) where
  f : Rates
  j : Design m n p
  s : Lane m p
  e : Departure s
  D : Swing e
  r : Link A e d n
  z : Code A (Duo m)

namespace Incoming

variable (g : Guard (Incoming A d m n p))
    (v : Resident g.spec.s) (x : Locked g.spec.D.berth)
    (b : Budget.TransferSet g.spec.D) (size : ℕ) (hs : size = g.spec.e.size)
    (old : Inspect.Files g.spec.r.old c a) (parcel : EC g.spec.r.parcel c a)
    (y₁ : EC g.spec.z c 1)
    (plan : Blueprint g.spec.f g.spec.j c t) (hc : 65536+2*a ≤ c)

@[noinline,nospecialize] def play (h : K → ℕ)
    (y : Storage A K) :=
  (augmented (r:=g.spec.r) v x b size hs old parcel y₁ plan hc).run h y

@[noinline,nospecialize] def feed :
    FF ((RowDirectory.required g.spec.D).extend g.spec.r g.spec.f g.spec.j g.spec.z)
      c 32768 where
  run h y := play g v x b size hs old parcel y₁ plan hc h y
  ok := (augmented (r:=g.spec.r) v x b size hs old parcel y₁ plan hc).ok
  same := (augmented (r:=g.spec.r) v x b size hs old parcel y₁ plan hc).same

end Incoming

@[macro_inline] def charge (v : Resident s) (x : Locked D.berth)
    (b : Budget.TransferSet D) (size : ℕ) (hs : size = e.size)
    (old : Inspect.Files r.old c a) (parcel : EC r.parcel c a)
    {z₀ : Code A (Duo m)} (y₁ : EC z₀ c 1)
    (plan : Blueprint f j c t) (hc : 65536+2*a ≤ c) :
    FF ((RowDirectory.required D).extend r f j z₀) c 32768 :=
  Guard.call (P:=fun v : Incoming A d m n p =>
    Resident v.s → Locked v.D.berth → Budget.TransferSet v.D →
      ∀ size : ℕ, size=v.e.size → Inspect.Files v.r.old c a → EC v.r.parcel c a →
      EC v.z c 1 → Blueprint v.f v.j c t → 65536+2*a ≤ c →
      FF ((RowDirectory.required v.D).extend v.r v.f v.j v.z) c 32768)
      Incoming.feed ⟨f,j,s,e,D,r,z₀⟩ v x b size hs old parcel y₁ plan hc

end Main

end Handover
end Rank2.UniformForest.Interior
