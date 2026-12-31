import Rank2.UniformForest.DensePacking
import Rank2.UniformForest.GatherPorts
import Rank2.UniformForest.LedgerBook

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


noncomputable def log (x : Envelopes Y) (u : Batch routes) : Archive Y :=
  ⟨second x, routes, results u⟩

theorem key (x : Envelopes Y) (u : Batch routes) (i : Route routes) :
    (log x u).itemKey i = (site routes i).val :=
  Nat.add_comm _ _

def prepare (D : Sheet m) (i j : Fin m) (t : Bare m p) : Arrow m p :=
  ⟨i,j,(i,opposite (D.read i).pivot.2),t.arm,t.u,t.v,t.full.c,t.part.c⟩

@[macro_inline] def emit (l : Layout Y) (u : Batch routes) (i : Area m) :
    Option (Arrow m p) :=
  (u.u.data.get i).map (prepare l.physical (row i) (col i))

theorem emitted (l : Layout Y) (x : Envelopes Y)
    (u : Batch routes) (i : Route routes) :
    emit l u (site routes i) = some (Arrow.pack (log x u) i) := by
  rw [emit,u.stored]
  change some (prepare _ (row (address _ _)) (col (address _ _)) _) = _
  rw [row_address,col_address]
  let o := Ref.point (atRoot Y i.1) i.1 rfl
  have hp := l.pivot_eq o
  rw [show o.idx = i.1 from Ref.idx_point ..] at hp
  unfold prepare Arrow.pack
  rw [←hp]
  rfl

theorem packed_log (l : Layout Y) (x : Envelopes Y) (u : Batch routes) :
    (List.finRange (m*m)).filterMap (emit l u) =
      (serial (log x u).itemKey).map (Arrow.pack (log x u)) := by
  refine packed (σ:=site routes) (key x u) (emitted l x u) ?_
  intro j hj
  rw [emit,u.u.empty j hj]
  rfl

end Ports
end Queue
end Rank2.UniformForest
