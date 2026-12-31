import Rank2.UniformForest.MovementLeave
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
variable {o : Report s.Y}

abbrev due (m : ℕ) := (6*m+6+1)+(2+Catalog.charge m+1+64*(m+1)+1+Inbox.postage m+1)+1

@[macro_inline] def dispatch
    (v : Protect.Files s) (u : Fin m → Fin 2) (t : Ticket o)
    (A : Wire) (hc : 1 ≤ c) :
    FF' (A:=Point m) (V:=fun _ : Departure s => Point m)
      ((t.view A).2.deck.dispatch.bind fun k =>
        let e : Departure s := ⟨u,Visit.flightFrom s.berth.pins (t.view A) k⟩
        if e.legal then .send e .arg else .fail)
      view c (due m) := by
  refine (Beacon.dispatch t.output.receipt.deck (Point m) _ hc).play.bind ?_
  intro k
  have hp := Inbox.posted v.known.layout (Protect.coded v.known) t k v.pin A
  refine FF'.charge _ ⟨hp.work,Nat.eq_zero_of_le_zero hp.peak⟩ ?_
  exact leave (A:=A) u t v.known.layout _ hp.val c

@[noinline,nospecialize] def exit (g : Guard (Lane m p))
    (o : Report g.spec.Y) (v : Protect.Files g.spec)
    (u : Fin m → Fin 2) (t : Ticket o)
    (A : Wire) (hc : 1 ≤ c)
    (h : K → ℕ) (y : Storage (Point m) K) :=
  (dispatch v u t A hc).run h y

end Movement
end Rank2.UniformForest.Interior
