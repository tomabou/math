import GMP.Panels.Schedule.KernelSteps
import GMP.Panels.Schedule.Begin
import GMP.Panels.Schedule.Outcome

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
open scoped symmDiff

def assets (_h : FrozenChart G s t k a) (cap : ℕ) : Kernel.Assets :=
  ((k+1,cap),GMP.mask s,a.positions,a.gates)

def scanInput {S : Type} (ε : Bool) (cap : ℕ) (w : S) : Kernel.Supply S :=
  ((w,h.assets cap),h.frozenInput ε)

def fitted (ε : Bool) (bits : Array Bool) (r : Store) (u : Timing) : Installed :=
  ((((h.folder ε h.blankLedger,u),h.book bits),r),h.pack.1.2)

theorem test_array : h.pack.1.2.2 = h.tests := by unfold pack tests; rfl

def Gives (ε : Bool) (cap : ℕ) (z : Kernel.Answer) :=
  ∃ B : h.Bag, B.Bounded ε ∧ B.days ≤ cap ∧ (B.days < cap → Sheet.Exhausted B ε) ∧
    z = (GMP.mask (s ∆ B.proposal),decide (B.days = cap))

theorem Gives.law {h : FrozenChart G s t k a} {ε : Bool} {cap : ℕ} {z : Kernel.Answer}
    (ok : h.Gives ε cap z) (hs : Lower G.matrix s (2*k+1)) :
    ∃ o : GMP.Driver.Outcome m,
      GMP.Driver.TableLaw G.matrix (if ε then 1 else 2*k+1) cap k s o ∧
        z = (GMP.mask o.chosen,o.entry.full) := by
  obtain ⟨B,bound,lim,done,rfl⟩ := ok
  exact ⟨B.outcome cap,B.law hs bound lim done,rfl⟩

namespace Numeric

variable {h} {ε : Bool} {S : Type} {D : Dispatch.Service S} (N : h.Numeric ε D)
  (P : h.Calendar)

theorem input_eq (cap : ℕ) (bits : Array Bool) (r : Store) (u : Timing) (w : S) :
    Kernel.input (h.assets cap) (h.fitted ε bits r u) w =
      (N.driver P).launch cap h.tests (GMP.mask s) (h.folder ε h.blankLedger) u
        (h.book bits) (w,r) := by
  rw [← h.test_array]
  rfl

end Numeric

end GMP.Panels.FrozenChart

