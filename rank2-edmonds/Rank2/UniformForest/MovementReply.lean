import Rank2.UniformForest.MovementDispatch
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

namespace Movement
@[noinline,nospecialize] def present (g : Guard (Lane m p))
    (o : Report g.spec.Y) (v : Protect.Files g.spec)
    (u : Fin m → Fin 2) (t : Ticket o)
    (A : Wire) (hc : 1 ≤ c)
:
    FF' (A:=Point m) (V:=fun _ : Departure g.spec => Point m)
      ((t.view A).2.deck.dispatch.bind fun k =>
        let e : Departure g.spec := ⟨u,Visit.flightFrom g.spec.berth.pins (t.view A) k⟩
        if e.legal then .send e .arg else .fail)
      view c (due m) where
  run h y := exit g o v u t A hc h y
  ok := (dispatch v u t A hc).ok
  same := (dispatch v u t A hc).same

@[macro_inline] def reply {o : Report s.Y} (v : Protect.Files s) (u : Fin m → Fin 2)
    (t : Ticket o) (A : Wire) (hc : 1 ≤ c) :
    FF' (A:=Point m) (V:=fun _ : Departure s => Point m)
      ((t.view A).2.deck.dispatch.bind fun k =>
        let e : Departure s := ⟨u,Visit.flightFrom s.berth.pins (t.view A) k⟩
        if e.legal then .send e .arg else .fail)
      view c (due m) :=
  Guard.call (P:=fun s : Lane m p =>
    (o : Report s.Y) → Protect.Files s → (u : Fin m → Fin 2) → (t : Ticket o) →
    (A : Wire) → 1 ≤ c →
        FF' (A:=Point m) (V:=fun _ : Departure s => Point m)
      ((t.view A).2.deck.dispatch.bind fun k =>
        let e : Departure s := ⟨u,Visit.flightFrom s.berth.pins (t.view A) k⟩
        if e.legal then .send e .arg else .fail)
      view c (due m)) present s o v u t A hc

end Movement
end Rank2.UniformForest.Interior
