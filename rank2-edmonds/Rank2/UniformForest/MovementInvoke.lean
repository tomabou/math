import Rank2.OnlineRetry.Interface
import Rank2.UniformForest.InteriorFlight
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

namespace Binder

open OnlineAssets OnlineSecant

variable {N depth maxTests : ℕ}

abbrev fare (m t a depth maxTests : ℕ) :=
  allowance m t a (OnlineRetry.budget m depth (a+64) maxTests)

def Invoke (z : Binder A m d p) (E : Engine d m (Channel p))
    (hd : 15 ≤ d) (c t a depth maxTests N : ℕ) :=
  (∀ k hk, OnlineAssets.Service (z.g k hk) c t) →
  EC z.Z c a → OnlinePile.Accessor z.q c a →
  (l : Layout z.Y) → (o : Report z.Y) → Lists l o → Pins z.X →
  Runner E c → (l₀ : Travel.Rules m p) →
  FF' (Visit.travel o.view z.X hd z.Z z.q z.g E depth maxTests l₀)
    (Ticket.view (o:=o) A) N (fare m t a depth maxTests)

@[noinline,nospecialize] def invoke
    (z : Guard (Binder A m d p)) (E : Guard (Engine d m (Channel p)))
    (hd : 15 ≤ d) (hn : 0 < depth)
    (hu : a+2*levels m+48 ≤ c)
    (hb : Budget c (a+64+2+2+4) depth depth N) :
    Invoke z.spec E.spec hd c t a depth maxTests N := by
  intro h e x l o u y g l₀
  have hc := hb.localFee
  have hf := hb.stages
  exact Guard.call (P:=fun v => Binder.Finish z o hd E.spec depth maxTests v c N
    (OnlineRetry.budget m depth (a+64) maxTests) →
      FF' (Visit.travel o.view z.spec.X hd z.spec.Z z.spec.q z.spec.g E.spec depth
        maxTests v) (Ticket.view (o:=o) A) N (fare m t a depth maxTests))
    (fun v y₀ => Binder.execute z h x.base e x.center l o u y hd (by omega)
      hu E v y₀ (by omega)) l₀ (OnlineRetry.interface z l o hd e x E g l₀ depth maxTests hn hb)

@[macro_inline] def committed
    (z : Binder A m d p) (E : Engine d m (Channel p))
    (hd : 15 ≤ d) (hn : 0 < depth)
    (hu : a+2*levels m+48 ≤ c)
    (hb : Budget c (a+64+2+2+4) depth depth N) :
    Invoke z E hd c t a depth maxTests N :=
  Guard.call (P:=fun z => Invoke z E hd c t a depth maxTests N)
    (fun g => Guard.call (P:=fun E => Invoke g.spec E hd c t a depth maxTests N)
      (fun k => invoke g k hd hn hu hb) E) z

end Binder
end Rank2.UniformForest.Interior
