import GMP.Hinge.Ordinary
import GMP.Panels.Direction.Reach

/-!
# Using geometric certificates during a short sweep

The certificate is a logical invariant of the numeric choice of
pairing. In particular it is not an extra input to the routines.
-/

namespace GMP.Four

structure Review (accept : Pattern → Prop) (q : Quad ℕ) (f : ℕ → Bool) : Prop where
  cannot : ∀ p, accept p → ¬ (q.perm p).Both f
  repair : q.Both f → accept (Scene.fix q f)

theorem Scene.Sound.review {E U Y C : Type} {m : Scene ℕ E U Y C} {y : Y}
    {accept : Pattern → Prop} {q : Quad ℕ} {f : ℕ → Bool}
    (good : m.Sound) (eq : m.row y = q) (ok : ∀ p, accept p ↔ ∃ d, m.Seal y d p)
    (law : m.Excludes y f) : Review accept q f := by
  subst q
  refine ⟨?_,fun bad => (ok _).mpr (good.correct law bad)⟩
  intro p x
  obtain ⟨_,sealedPair⟩ := (ok p).mp x
  exact law sealedPair.valid

end GMP.Four

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {J K : h.Peak} {p : h.Loose}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

open Commit

open GMP.Plugs
variable {c₁ c₂ : h.Terminal} {v : h.Tile} {v₀ : h.Draft}
  {b : Bool} {z₀ : Fin n} {p₁ p₂ : Units} {S : Plugs.Store}

open GMP.Shell.Meta GMP.Cost Plugs

variable {W : Type} {get : Plugs.Get W} {w₀ : W}
  {R : Array Tree.Row} {P : Tour.Points} {rot : ℕ → ℕ} {X : Array ℕ} {c c₁' c₂' : ℕ}
  {o : Flag n m}

open GMP.Contact
variable {v₁ v₂ : Mark} {B : h.Bag} {g' : h.Group}

variable {r₁ r₂ r₃ : Row n m} {ε : Bool} {D₁ : Front (Row n m)}
attribute [local irreducible] pack

open Face.Stair GMP.Refresh GMP.Rays
variable {g : h.Group} {C E : SignalSpace n m} {rank : ℕ → ℕ}

open GMP.Cords GMP.Queries
open GMP.Queries.Tracks (Pairs)
variable {α β : Ticket} {u₁ u₂ : Couple}

noncomputable def beam (rank : ℕ → ℕ) (r : Row n m) :=
  voice rank (h.stencil (h.upperPort (h.token r)))

namespace Bag

variable {h} (B : h.Bag)

def Line (r y : Row n m) :=
  B.sense false r ∧ h.rank r = h.rank y+1 ∧ B.Clear r ∧ ¬B.Latched r

def Tested (y : Row n m) :=
  B.sense false y ∧ h.rank y ≤ k ∧ h.suspended y = false ∧ h.rank y % 2 ≠ 0

structure Screens (S : Plugs.Store) (rank : ℕ → ℕ)
    (accept : Row n m → Four.Pattern → Prop) : Prop where
  one : ∀ {r y}, B.Tested y → Short.Vital (B.view false).virtual y → B.Line r y →
    Four.Review (accept y) (h.quad S true y) (h.beam rank r)
  two : ∀ {r w y z}, B.Tested y → B.Tested z → (B.view false).virtual.Possible y z →
    B.Line r y → B.Line w y →
    (B.view false).virtual.A r y ≠ 0 → (B.view false).virtual.A w y ≠ 0 →
    (B.view false).virtual.A r z ≠ 0 → (B.view false).virtual.A w z ≠ 0 →
    Four.Review (accept y) (h.quad S true y) (Four.Scene.add (h.beam rank r) (h.beam rank w))
  hidden : ∀ {r w y z}, B.Tested y → B.Tested z → (B.view false).virtual.Possible y z →
    B.sense false r → B.sense false w → B.forced r w → h.rank r = h.rank y+1 →
    (B.view false).virtual.A w z ≠ 0 → h.Apart r y → ¬ B.Latched r →
    Four.Review (accept y) (h.quad S true y) (h.beam rank r)

end Bag

structure Geometry (S : Plugs.Store) where
  permit : h.Bag → (ℕ → ℕ) → Row n m → Four.Pattern → Prop
  screens : ∀ {B : h.Bag} {rot rank}, B.Reachable → B.Bounded false →
    Tour.Realizes G B.activeAt rot rank → B.Screens S rank (permit B rank)
  persist : ∀ {B : h.Bag} {rot rank rank' Z}, B.Reachable → B.Bounded false →
    (Y : (B.view false).Day Z) → Corridor.Paired (k+1) Z →
    Tour.Realizes G B.activeAt rot rank → Tour.Realizes G (B.next Y).activeAt rot rank' →
    ∀ {r p}, permit B rank r p → permit (B.next Y) rank' r p

end GMP.Panels.FrozenChart

