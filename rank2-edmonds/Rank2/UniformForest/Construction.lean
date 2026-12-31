import Rank2.UniformForest.Snapshot
import Rank2.OnlineBristle.Projection

set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Queue
open Forest OnlineLocal

variable {A : Wire} {c : ℕ} {Y : Memory m p} {D : Sheet m}
    {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}

variable {B W E : Support m} {i j : Fin m} {r : Road m}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {u : Code A (Forecast.Rows m)} {z : Sample A m (Fin p)}


open PairScan

variable {T : Forest.Tree B} {L : Lead m (Fin p)} {G : Guide m (Fin p)}
    {f g : Bank A Unit (Line m)} {a : Sample A m (Option (Fin p))}

variable {I J : Type} {iOrder : I → ℕ} {jOrder : J → ℕ}

variable {s : Sight A Y} {l : Layout Y} {o : Ref Y}
    {e : I → Line m} {d : ℕ}

variable {z₁ : Bank A (Line m) I} {a₁ : Bank A (Line m) Unit}
    {P : Shelf A m}

variable {O : Memory m p} {U : Finset Y.nodes}
    {H : Tracks O Y} {book : Archive O} {W₀ : Archive.Advice book H}
    {R : Y.nodes → Shelf A m}

namespace Ports

variable {z₂ : Bank A (Line m) (Line m)}

variable {routes : Routes Y}


def budget (m : ℕ) :=
  let first := (m*m)*3+1+1+1+1
  let next := m*(24+3)+51*m+16
  first+(capFee m+1+(fee m+(next+(2+summarizing m+1)+1)+1)+1)+1

@[macro_inline] def assemble (t : Chart s c b) (hc : 3*b+530 ≤ c) :
    FF' (Archive.construct s) Snapshot.view c (budget m) := by
  let hz : ∀ i j, EC (Forecast.project Y.cover s.middle s.rows i j) c (b+2) :=
    OnlineBristle.projectEC t.layout.physical t.layout.valid
      (q:=s.middle) (b:=b) (fun i j => t.base.slot (.core i j))
      t.forecast (by omega)
  let a : ∀ i, EC (s.current i ()) c b := fun i => t.base.slot (.terminal i Board.live)
  unfold Archive.construct budget
  refine (all t.layout hz a (by omega)).play.bind
    (b':=capFee m+1 + (fee m+(m*(24+3)+51*m+16+(2+summarizing m+1)+1)+1)+1) ?_
  intro u
  refine (admit t.layout u).play.bind
    (b':=fee m+(m*(24+3)+51*m+16+(2+summarizing m+1)+1)+1) ?_
  intro d
  refine (transfer u t d (by omega)).bind
    (b':=m*(24+3)+51*m+16+(2+summarizing m+1)+1) ?_
  intro t₀
  refine (gather t hz (by omega)).bind (b':=2+summarizing m+1) ?_
  intro x
  exact finalize t.layout x t₀ (short u)

structure Source (A : Wire) (m p : ℕ) where
  memory : Memory m p
  sight : Sight A memory

set_option maxHeartbeats 800000 in
@[noinline,nospecialize] def execute (s : Guard (Source A m p))
    (t : Chart s.spec.sight c b) (hc : 3*b+530 ≤ c)
    (h : K → ℕ) (x : Storage A K) :=
  (assemble t hc).run h x

@[noinline,nospecialize] def work (s : Guard (Source A m p))
    (t : Chart s.spec.sight c b) (hc : 3*b+530 ≤ c) :
    FF' (Archive.construct s.spec.sight) Snapshot.view c (budget m) where
  run h x := execute s t hc h x
  ok := (assemble t hc).ok
  same := (assemble t hc).same

@[macro_inline] def construct (t : Chart s c b) (hc : 3*b+530 ≤ c) :
    FF' (Archive.construct s) Snapshot.view c (budget m) :=
  Guard.call (P:=fun g : Source A m p =>
    Chart g.sight c b → 3*b+530 ≤ c →
      FF' (Archive.construct g.sight) Snapshot.view c (budget m))
    work ⟨Y,s⟩ t hc

end Ports
end Queue
end Rank2.UniformForest
