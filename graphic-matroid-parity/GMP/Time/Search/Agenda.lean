import GMP.Time.Search.Plant
import GMP.Time.Search.Policy
import GMP.Time.Search.Exists

/-!
# Calendar obligations at phase boundaries

All upper contacts use the logical block of the current slot, and
the two-unit encoding already held in the mutable directory.
The growth and contact windows refer to the actual cursor returned
by opening a phase. They may shrink as the search progresses.
-/

namespace GMP.Search.Schedule

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change GMP.Outer

variable {Z X Y : Type} {n m : ℕ}

structure Agenda (P : Plant Z X Y) (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m) where
  independent : UMP.Independent G.matrix s
  before : ℕ → Station Z → Prop
  lower : ℕ → Station Z → Prop
  upper : ℕ → Station Z → Prop
  reserve : Station Z → ℕ
  budget : ℕ
  low : ∀ k, Policy P.lower G s k (Core.lowerGrid G.matrix s k) (lower k) reserve budget
  high : ∀ k, Policy P.upper G s k (Core.upperGrid G.matrix s k) (upper k) reserve budget
  enter : ∀ ⦃k q⦄, before k q → (machine G.matrix s).Ready (valid G.matrix s) k (q.view G s) →
    let z := P.enter.run (k,q)
    z.1.core = q.core ∧ lower k z.1 ∧ z.2 + reserve z.1 ≤ reserve q + budget
  bridge : ∀ ⦃k q⦄, lower k q → (machine G.matrix s).Grown (valid G.matrix s) k (q.view G s) →
    let z := P.bridge.run q
    z.1.core = q.core ∧ upper k z.1 ∧ z.2 + reserve z.1 ≤ reserve q + budget
  advance : ∀ ⦃k q⦄, upper k q →
    (machine G.matrix s).Ready (valid G.matrix s) (k+1) (q.view G s) → before (k+1) q
  discovery : ∀ ⦃k q⦄, lower k q →
    (machine G.matrix s).Ready (valid G.matrix s) k (q.view G s) →
    Nonempty (Grow.Window (machine G.matrix s) (q.view G s) k (P.lower.pending q))
  contact : ∀ ⦃k q⦄, upper k q →
    (machine G.matrix s).Grown (valid G.matrix s) k (q.view G s) →
    ∃ f, q.core.Ready G s (q.view G s) f ∧
      Nonempty (Window (Physical.contacts (config G.matrix s) (q.view G s) (baseAt G s) f num)
        k (P.upper.pending q))

namespace Agenda

variable {P : Plant Z X Y} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    (A : Agenda P G s)

def active (q : Station Z) :=
  ∃ k, A.before k q ∨ A.lower k q ∨ A.upper k q

/-- The limits on setup and release concern just the additional
calendar work. The common scalar initialization is charged separately. -/
structure Funded (A : Agenda P G s) (C : ℕ) : Prop where
  setup :
    let b := (boot (board G s)).1
    let z := P.seed.run b
    z.1.core = b.2.2 ∧ A.before 0 z.1 ∧
      z.2 + A.reserve z.1 ≤ C * m * Time.width n
  release : ∀ ⦃q⦄, A.active q →
    let z := P.release.run q
    q.Sound G s ∧ z.1 = (board G s,q.core) ∧
      q.core.data.rows = (boot (board G s)).1.2.2.data.rows ∧
      z.2 ≤ C * m * Time.width n
  daily : (A.budget : ℝ) ≤ C * Time.scale n (1/4)

end Agenda
end GMP.Search.Schedule
