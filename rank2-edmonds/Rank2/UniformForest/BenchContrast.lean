import Rank2.UniformForest.BenchRefresh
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


namespace Contrast

structure Choice (A : Wire) (m n p d : ℕ) where
  s : Lane m p
  e : Departure s
  flow : Flow A (Scene.wire (m:=m) (p:=p) d n)

variable (g : Guard (Choice A m n p d))
    (v : Resident g.spec.s) (q u : Thin.Choice (Fin p))
    (l : Thin.Choice (Line m))
    (h : Fintype.card (Second g.spec.e q u) ≤ width m)
    (h' : Fintype.card (SpaceIndex g.spec.s l) ≤ 4*width m)

abbrev added (m b : ℕ) :=
  b+4096*(m+1)+cost (4*width m)+1+cost (width m)+1+cost (width m)+1

variable (k : SideIndex g.spec.e q u → MainIndex g.spec.s l →
            Columns (pivot g.spec.s l) → Function.Injective (pivot g.spec.s l) →
            GF g.spec.flow Drafted.view c b)
    (j₀ : ¬Function.Injective (pivot g.spec.s l) → GF g.spec.flow Drafted.view c b)

@[macro_inline] def offer : GF g.spec.flow Drafted.view c (added m b) :=
  withSide v q u h fun x => verify v l h' (k x) j₀

@[noinline,nospecialize] def run
    (height : K → ℕ) (y : Storage A K) :=
  (offer g v q u l h h' k j₀).run height y

@[noinline,nospecialize] def invoke :
    GF g.spec.flow Drafted.view c (added m b) where
  run height y := run g v q u l h h' k j₀ height y
  ok := (offer g v q u l h h' k j₀).ok
  same := (offer g v q u l h h' k j₀).same

@[macro_inline] def install {R : Flow A (Scene.wire (m:=m) (p:=p) d n)}
    (v : Resident s) (q u : Thin.Choice (Fin p)) (l : Thin.Choice (Line m))
    (h : Fintype.card (Second e q u) ≤ width m)
    (h' : Fintype.card (SpaceIndex s l) ≤ 4*width m)
    (k : SideIndex e q u → MainIndex s l →
      Columns (pivot s l) → Function.Injective (pivot s l) →
        GF R Drafted.view c b)
    (j₀ : ¬Function.Injective (pivot s l) → GF R Drafted.view c b) :
    GF R Drafted.view c (added m b) :=
  Guard.call (P:=fun x : Choice A m n p d =>
    Resident x.s → ∀ (q u : Thin.Choice (Fin p)) (l : Thin.Choice (Line m)),
      Fintype.card (Second x.e q u) ≤ width m →
      Fintype.card (SpaceIndex x.s l) ≤ 4*width m →
      (SideIndex x.e q u → MainIndex x.s l →
        Columns (pivot x.s l) → Function.Injective (pivot x.s l) →
        GF x.flow Drafted.view c b) →
      (¬Function.Injective (pivot x.s l) → GF x.flow Drafted.view c b) →
      GF x.flow Drafted.view c (added m b)) invoke ⟨s,e,R⟩ v q u l h h' k j₀
end Contrast

end Handover
end Rank2.UniformForest.Interior
