import Rank2.UniformForest.BenchFacing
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



variable {z₀ : Thin.Choice (Line m)}
open OnlineStrips
set_option maxHeartbeats 740000
set_option maxRecDepth 10000

structure Face (A : Wire) (d m n p : ℕ)
    (q u : Thin.Choice (Fin p)) (l : Thin.Choice (Line m)) where
  s : Lane m p
  e : Departure s
  D : Swing e
  r : Link A e d n
  w : Code A (Expansion.Columns m p)
  i : Code A (Supply e q u)
  y : Code A (Extended s.I (Line m) l)
  k : Code A (Cup.Pair n D.Z (pivot s l))

namespace Face
variable (q u : Thin.Choice (Fin p)) (l : Thin.Choice (Line m))
    (o : Guard (Face A d m n p q u l))
    (v : Facing o.spec.D q u l) (b₀ : Baseline o.spec.r o.spec.w o.spec.i c a)
    (b₁ : EC o.spec.y c a) (b₂ : EC o.spec.k c a)
    (x : Result A o.spec.D.Z (pivot o.spec.s l))

@[noinline,nospecialize] def ready
    (h : K → ℕ) (y : Storage (Both A (OnlineStrips.resume x).wire) K) :=
  (resolved A v b₀ b₁ b₂ x).run h y

@[noinline,nospecialize] def close :
    GF (o.spec.D.showLive (o.spec.r.pull .fst) (.seq .fst o.spec.w)
      (.seq .fst o.spec.i) (.seq .fst o.spec.y)
      (.seq .fst o.spec.k) (OnlineStrips.resume x) .snd) Drafted.view c (closing m a) where
  run h y := ready q u l o v b₀ b₁ b₂ x h y
  ok := (resolved A v b₀ b₁ b₂ x).ok
  same := (resolved A v b₀ b₁ b₂ x).same

end Face

abbrev exiting (m a : ℕ) := 1+2048+2+closing m a+1

theorem columns_count (hi : Function.Injective (pivot s l)) :
    Fintype.card (SpaceIndex s l) ≤ 2*m := by
  have h := Fintype.card_le_of_injective _ hi
  simpa [Line,Nat.mul_comm] using h

theorem spanBound (v : Resident s) (hi : Function.Injective (pivot s l)) :
    Address.span (SpaceIndex s l) ≤ 16*(m+1) := by
  change Address.span s.I + l.1 ≤ _
  have hs := v.leftSpan
  have hh := columns_count hi
  rw [main_size] at hh
  unfold width at hs
  omega

end Handover
end Rank2.UniformForest.Interior
