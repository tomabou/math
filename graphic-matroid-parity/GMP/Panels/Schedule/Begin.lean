import GMP.Panels.Schedule.Booted
import GMP.Panels.FutureRestart

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

attribute [local irreducible] charts pack

open Commit

open Colors Dispatch Stack

namespace Numeric

variable {h} {ε : Bool} {S : Type} {D : Dispatch.Service S} (N : h.Numeric ε D)
  (P : h.Calendar)


noncomputable def first : N.Moment := ⟨h.emptyBag,N.start,GMP.Panels.Cuts.Setup.initial⟩

theorem initialized : N.OK N.first :=
  ⟨N.ready,Bag.empty_bounded h ε,h.empty_time ε⟩

noncomputable def base := N.catalog h.emptyBag N.start

theorem initial_fit {w : S} {r : Store} (rep : Rep (h.atStart ε) r)
    (ready : N.base.valid (h.atStart ε) w) :
    Fits N.base (h.atStart ε) (w,r) := by
  refine ⟨rep,ready,?_⟩
  intro i j eq
  rw [base,N.level _ _ N.ready]
  exact h.same_level (h.shade_eq eq)

theorem finish_all {y : N.Moment} {V : Finset ℕ} {xs : Traces (numRows n m)}
    (schedule : ∀ r w, (r,w) ∈ xs ↔ h.central r w)
    (complete : (N.driver P).arena.Exhausts (y,V) xs) :
    Sheet.Exhausted y.bag ε := by
  intro p central
  exact complete _ _ ((schedule _ _).mpr central) (p.possible _ le_rfl)

end Numeric

end GMP.Panels.FrozenChart
