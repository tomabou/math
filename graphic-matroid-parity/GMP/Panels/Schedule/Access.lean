import GMP.Panels.Schedule.Conduct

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


/-- The ordinary service answers on all rows. -/
def Full : Prop :=
  ∀ B x, N.valid B x → B.Bounded ε →
    Supports D (B.view ε).virtual (N.catalog B x)

/-- A short service includes the checked descent mechanism for a witness. -/
def Brief (H : Short.Tools S) : Prop :=
  ∀ B x, N.valid B x → B.Bounded ε →
    ∃ L : Short.Guide (B.view ε).virtual,
    ∃ Q : Short.Protocol L (N.catalog B x) H (Short.inspector D H),
      (Q.unit+13)*(k+2) ≤ (N.catalog B x).price

theorem full_access (service : N.Full) : (N.driver P).Ordinary := by
  intro x ok
  exact service _ _ ok.valid ok.bound

theorem brief_access {H : Short.Tools S} (service : N.Brief H) :
    (N.driver P).ShortAccess H := by
  intro x ok
  exact service _ _ ok.valid ok.bound

def ValidOutput (cap : ℕ) (w : S) (z : GMP.Cost.Run Kernel.Answer) : Prop :=
  ∃ o : GMP.Driver.Outcome m,
    GMP.Driver.TableLaw G.matrix (if ε then 1 else 2*k+1) cap k s o ∧
      z.1 = (GMP.mask o.chosen,o.entry.full) ∧ z.2 ≤ N.quote w cap

theorem correct (program : Trial (Aux × S))
    (systems : ∀ P : h.Calendar, Nonempty (N.driver P).System ∧
      (N.driver P).arena.Runs program)
    (small : k ≤ n+1) (hs : Lower G.matrix s (2*k+1)) (w : S)
    (valid : N.base.valid (h.atStart ε) w) (cap : ℕ)
    (cover : cap ≤ Capped.cap n k) :
    N.ValidOutput cap w (Kernel.run program (h.scanInput ε cap w)) := by
  obtain ⟨work,price⟩ := N.conduct program small w valid systems cap cover
  obtain ⟨out,ok,done⟩ := work.law hs
  exact ⟨out,ok,done,price⟩

end Numeric

end GMP.Panels.FrozenChart

