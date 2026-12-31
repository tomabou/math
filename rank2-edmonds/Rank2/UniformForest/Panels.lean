import Rank2.UniformForest.Grid
import Rank2.Forest.Votes

/-! Access contracts for primary and supplemental columns. Each
ordered stream is direct access. Lookup never needs to order the
keys while a grid is being scanned. -/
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


structure Columns (e : I → Line m) where
  slots : Stream I
  order : slots.Sorted (columnKey ∘ e)
  value : I → Line m
  correct : ∀ i, value i = e i

structure Panel (r : Shelf A m) (c b : ℕ) where
  slots : Stream r.keys
  order : slots.Sorted r.order
  value : r.keys → Line m
  correct : ∀ i, value i = r.column i
  read : ∀ i j, EC (r.bank i j) c b

abbrev Panels (Y : Memory m p) (S : Finset Y.nodes)
    (r : Y.nodes → Shelf A m) (c b : ℕ) :=
  ∀ t : Ref Y, t.idx ∈ S → Panel (r t.idx) c b

/-- For admissible contracted trees the input and output pivots
occupy opposite coordinates of the root. -/
def Rooted (Y : Memory m p) :=
  ∀ i, Y.forest.inPivot i = (atRoot Y i, opposite (Y.forest.outPivot i).2)

structure Layout (Y : Memory m p) where
  physical : Sheet m
  grouped : Slots.Book m m
  valid : Describes physical Y
  slots : grouped.Valid
  owner : ∀ v, grouped.owners.get v = (physical.read v).owner
  input : Rooted Y

structure Chart (s : Sight A Y) (c b : ℕ) where
  layout : Layout Y
  record : Record m p
  ready : record.view Y = s.advice
  base : Reader s.q c b
  forecast : EC s.rows c b

structure Vote (m p : ℕ) where
  starts : Vector (Option (Entrance m p)) m
  outside : Vector (Option (Ray m p)) m

noncomputable def Vote.view (Y : Memory m p) (v : Vote m p) : Ballot Y :=
  Reserve.vote Y v.starts.get (fun i => v.outside.get (atRoot Y i))

end Queue
end Rank2.UniformForest
