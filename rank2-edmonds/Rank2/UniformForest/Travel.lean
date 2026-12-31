import Rank2.UniformForest.Find
import Rank2.Forest.Simultaneous

/-! Runtime records passed between the two-point search and the batch
of displacement proposals. All uses of abstract root labels or old
code syntax in the structures below are erased. -/
set_option autoImplicit false
namespace Rank2.UniformForest.Travel
open Forest Online Circuit

variable {A : Wire} {m p c b : ℕ} {Y : Memory m p}

abbrev Work (A : Wire) (m p : ℕ) := Job A m (Channel p) Unit
abbrev Rules (m p : ℕ) := List (Test (Key m (Channel p) Unit))

/-- The predicate is a constant-time lookup. The list is its sparse
representation. Both describe exactly the same set. -/
structure Payload (j : Work A m p) (c b : ℕ) where
  mask : Support m
  correct : mask = j.sites
  sites : List (Fin m)
  once : sites.Nodup
  listed : ∀ i, i ∈ sites ↔ j.sites i = true
  rules : Rules m p
  valid : rules = j.rules
  point : EC j.atPoint c b

structure Item (A : Wire) (m p c b : ℕ) where
  source : Guard (Work A m p)
  payload : Payload source.spec c b

noncomputable def Item.view (j : Item A m p c b) := j.source.spec

abbrev Jobs (A : Wire) (m p c b : ℕ) := List (Item A m p c b)
noncomputable def Jobs.view (l : Jobs A m p c b) := l.map Item.view

structure Deck (Y : Memory m p) (d : Retry.Deck m Y.nodes) where
  scope : Support m
  correct : scope = d.scope
  extra : List (Fin m × Secant.Signal m)
  valid : extra = d.extra.map (fun x => (atRoot Y x.1,x.2))

structure Receipt (Y : Memory m p) (r : Retry.Receipt m Y.nodes) where
  last : ℕ
  actual : last = r.last
  deck : Deck Y r.deck
  changes : Queue.Flags Y r.changes

structure Result (Y : Memory m p) where
  source : Guard (Retry.Receipt m Y.nodes)
  receipt : Receipt Y source.spec

noncomputable def Result.view (r : Result Y) := r.source.spec

end Rank2.UniformForest.Travel
