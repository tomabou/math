import GMP.Panels.DirectSweep
import GMP.Panels.Paired
import GMP.Panels.Preserve

/-!
# The hypotheses at a physical phase

These are statements about the numerical view, the physical record
indices, and the transition to the next view. The search, realization,
retirement, closure, permission and numerical-advance loops occur in
the derived program, not as hypotheses on the state transition.
-/

namespace GMP.Panels.Commit.Controller

open GMP.Cost Colors Dispatch Stack

variable {S X R : Type} {n : ℕ} {D : Service S} (G : Controller D X R n)

/-- Facts about a single frozen view. -/
structure Phase (x : X) where
  copies : Board.Copies (G.virtual x) (G.physical x) G.names.unit
  grouped : copies.Grouped (G.seed x)
  level : (G.catalog x).level = (G.virtual x).level
  bases : ∀ a, (G.virtual x).level a = 0 → (G.virtual x).source a = true →
    G.names.actual a = G.names.unit a
  plateau : ∀ j b, G.stored x j b → Partition b G.order ∧ Located (G.catalog x) b
  reads : ∀ j b, G.stored x j b → ∀ u, (G.seed x).Refines u →
    (G.virtual x).Accurate u → ∀ p : (G.virtual x).Path G.height,
    G.central (p.pair G.height).1 (p.pair G.height).2 →
    ReadsPath G.entry (funds (G.catalog x) u G.entryPrice) G.names (G.physical x)
      G.height b G.order p.pair

def submitted (G : Controller D X R n) (z : Positions (Fin n)) :=
  trace z (G.height+1)

def chosen (G : Controller D X R n) (z : Positions (Fin n)) :=
  sequenceOf z G.height

variable {G} {x y : X}

/-- The realized contacts form a physical path. The next set of
permissions and the numerical advance depend on that path. -/
structure Next (P : Phase G x) (y : X) (i k : Fin n) (j : Log) (b : Book)
    (p : (G.physical x).Path G.height) (z : Positions (Fin n)) where
  good : G.good y
  succeeds : G.change x (G.submitted z) y
  missed : ¬ (G.virtual y).Possible i k
  old : ∀ a b, (G.virtual y).forced a b → (G.virtual x).forced a b
  mate : ∀ a b, (G.virtual y).forced a b → ∀ i j, (G.virtual y).Reach i j →
    (i = a → (G.seed x).tint j = (G.seed x).tint b) ∧
    (j = a → (G.seed x).tint i = (G.seed x).tint b)
  common : ∀ a b, (G.seed y).tint a = (G.seed y).tint b →
    (G.seed x).tint a = (G.seed x).tint b
  advance : Board.Advance p (G.physical y)
  roots : ∀ a, (G.virtual x).level a = 0 →
    ((G.physical y).source (G.names.unit a) = true ↔
      (G.physical x).source (G.names.unit a) = true ∧ advance.survives (G.names.unit a))
  survival : ∀ a, (G.seed x).keep a = true →
    (advance.survives (G.names.unit a) ↔ (G.seed y).keep a = true)
  stable : (G.catalog y).price = (G.catalog x).price
  survey : CanSurvey P.copies p b G.order z
  registered : Admitted b G.order j.2.1 G.owner j.1.2 (G.chosen z)
  fresh : Fresh b G.order (G.chosen z)
  schedule : Cuts.ScheduleOK G.scheme (j.after b (G.chosen z)).tally b
    (G.dates x) (G.chosen z) (G.dates y)
  transition : ∀ U t U' t', Timing.Present G.scheme G.ranks (G.dates x) U t →
    Timing.Present G.scheme G.ranks (G.dates y) U' t' →
    ∀ u, (G.seed x).Refines u → (G.virtual x).Accurate u →
    ∀ m : Board.Footprints P.copies p u, ∀ v c,
      let removed := barred G.owner G.order G.ranks j b (G.chosen z) t t'
      Changes m b c removed v →
      G.stored y (j.after b (G.chosen z)) c ∧
      (∀ a, (G.seed x).keep a = true → ((G.seed y).keep a = true ↔ a ∉ removed)) ∧
      Nonempty (Moves (G.catalog x) (G.catalog y) v c z G.height G.movePrice)

structure System (G : Controller D X R n) where
  phase : ∀ x, G.good x → Phase G x
  roots : ∀ x, G.good x → ∀ i j, G.central i j →
    (G.virtual x).level i = G.height ∧ (G.virtual x).Reach i j
  rate : ∀ x, G.good x → Stack.rate (G.catalog x) ≤ G.tariff
  shift : ∀ x h j b, G.stored x j b → 0 < G.fuel x → ∀ p : (G.virtual x).Path G.height,
    G.central (p.pair G.height).1 (p.pair G.height).2 →
    ∀ z, ∀ r : Corridor G.names (G.physical x) G.height b G.order p.pair G.height z,
    Corridor.Paired G.height z →
    ∃ y, Nonempty (Next (phase x h) y (p.pair G.height).1 (p.pair G.height).2 j b
      r.after.path z)
  inherited : ∀ x q y, G.change x q y → G.good x ∧ G.good y ∧
    ∃ p : (G.physical x).Path G.height, Nonempty (Board.Advance p (G.physical y))

end GMP.Panels.Commit.Controller
