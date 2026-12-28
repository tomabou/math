import GMP.Room.Read
import GMP.Panels.Schedule.Numeric

/-!
# Installing the numerical workspace

The underlying registry stores only the data needed across
successive searches. It is independent of the three temporary
positions used in the realization reader.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {C E : SignalSpace n m}
  {V : Node n m → SignalSpace n m} {J K : h.Peak} {p : h.Loose} {g : h.Group}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

open Commit

open GMP.Plugs
variable {q : Option (Node n m)} {c₁ c₂ : h.Terminal} {v : h.Tile} {v₀ : h.Draft}
  {b : Bool} {z₀ : Fin n} {p₁ p₂ : Units} {S : Plugs.Store}

open GMP.Shell.Meta GMP.Cost Plugs

variable {W : Type} {get : Plugs.Get W} {w₀ : W}
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

variable {U : Plugs.Store} {f : Commit.Face (Flag n m)}
  {V : Type} {A : Room.Contact W V} {F : Commit.Funds V} {X₀ : Plugs.Source W}

attribute [local irreducible] pack Plugs.three

open Colors

variable {ε : Bool} {H : Dispatch.Service V}

structure RegistryPlan (h : FrozenChart G s t k a) (ε : Bool) {V : Type}
    (H : Dispatch.Service V) where
  X : Type
  valid : h.Bag → X → Prop
  start : X
  ready : valid h.emptyBag start
  catalog : h.Bag → X → Catalog H.directory (numRows n m)
  movePrice : ℕ
  tariff : ℕ
  level : ∀ B x, valid B x → (catalog B x).level = h.rank
  rate : ∀ B x, valid B x → Stack.rate (catalog B x) ≤ tariff
  moves : ∀ B x, valid B x → B.Bounded ε → B.days < Capped.cap n k → ∀ Z (Y : (B.view ε).Day Z),
    Corridor.Paired (k+1) Z → ∃ y, valid (B.next Y) y ∧
      (catalog (B.next Y) y).price = (catalog B x).price ∧
      ∀ v bits, ((B.next Y).view ε).initial.Refines v →
        ((B.next Y).view ε).virtual.Accurate v →
        ((B.next Y).view ε).signals bits →
        Nonempty (Commit.Moves (catalog B x) (catalog (B.next Y) y) v
          (h.book bits) Z (k+1) movePrice)

namespace RegistryPlan

variable {h} (N : h.RegistryPlan ε H)

def ProbeLaw (A : Room.Contact W V) (v : Plugs.Source W) (U : Plugs.Store) (d : ℕ) :=
  ∀ B x, N.valid B x → B.Bounded ε → ∀ u,
    (B.view ε).initial.Refines u → (B.view ε).virtual.Accurate u →
      (B.view ε).ReadsAt A (funds (N.catalog B x) u d) v U

noncomputable def install (ready : h.Prepared get (h.stems L R P w₀) c)
    (le : c ≤ d) (law : N.ProbeLaw A (h.stems L R P w₀) U d)
    (lib : Valid h L) (a₀ : ℕ) (fixed : ∀ arg, (routeCode.run arg).2 ≤ a₀) :
    h.Numeric ε (Room.service (Room.Static W) H) where
  X := N.X
  valid := N.valid
  start := N.start
  ready := N.ready
  catalog B x := Room.book (Room.kept (h.stems L R P w₀) U) (N.catalog B x)
  entry := Room.reader get A
  entryPrice := 3*d+a₀+14
  movePrice := N.movePrice
  tariff := N.tariff
  level := N.level
  rate := N.rate
  reads := by
    intro B x val bound u lower acc
    exact (B.view ε).serviced ready le (law B x val bound u lower acc)
      (B.permission ε) lib a₀ fixed
  moves := by
    intro B x val bound free Z Y paired
    obtain ⟨y,ok,pay,all⟩ := N.moves B x val bound free Z Y paired
    refine ⟨y,ok,pay,?_⟩
    intro v bits low ac set
    exact (all v bits low ac set).map (Room.moves _)

theorem installed (ready : h.Prepared get (h.stems L R P w₀) c)
    (le : c ≤ d) (law : N.ProbeLaw A (h.stems L R P w₀) U d)
    (lib : Valid h L) (a₀ : ℕ) (fixed : ∀ arg, (routeCode.run arg).2 ≤ a₀)
    (service : ∀ B x, N.valid B x → B.Bounded ε →
      Dispatch.Supports H (B.view ε).virtual (N.catalog B x)) :
    let T := N.install ready le law lib a₀ fixed
    ∀ B x, T.valid B x → B.Bounded ε →
      Dispatch.Supports (Room.service (Room.Static W) H) (B.view ε).virtual (T.catalog B x) :=
  fun B x ok b => Room.supports _ (service B x ok b)

end RegistryPlan

end GMP.Panels.FrozenChart
