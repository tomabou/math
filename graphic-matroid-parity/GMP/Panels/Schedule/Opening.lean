import GMP.Panels.Schedule.Driver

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


theorem empty_live (ε : Bool) (r : Row n m) :
    h.emptyBag.sense ε r ↔ h.allocatedRow r := by
  refine ⟨h.emptyBag.known,?_⟩
  intro printed
  cases eq : h.unpack r with
  | none => exact (h.unpack_empty.mp eq printed).elim
  | some v =>
    rcases v with z | d
    · apply (h.emptyBag.at_root eq).mpr
      rw [Bag.free,h.empty_spent,sdiff_empty]
      exact z.property
    apply (h.emptyBag.at_draft eq).mpr
    exact ⟨(h.empty_count d.group).trans_lt d.live.2.1,
      fun J _ => ⟨fun e => e.1.ne' (h.empty_count _),
        fun x _ => h.emptyBag.vacant_permits (h.empty_count _) x⟩⟩

theorem empty_front (ε : Bool) :
    (h.emptyBag.view ε).initial = h.frontOf h.allocatedRow := by
  exact congrArg h.frontOf (funext fun r => propext (h.empty_live ε r))

theorem empty_time (ε : Bool) :
    h.emptyBag.InTime ε GMP.Panels.Cuts.Setup.initial := by
  intro J _
  rw [h.emptyBag.dueDate_quiet (h.empty_count _)]
  rfl

def blankLedger := Array.replicate h.charts.2.size vacant

theorem blank_terminal (i : ℕ) : terminal h.blankLedger i = vacant := by
  simp [terminal,blankLedger,Array.getElem?_replicate]
  split <;> rfl

theorem empty_ledger (ε : Bool) :
    h.emptyBag.LedgerOK ε h.blankLedger := by
  constructor
  · rw [blankLedger,Array.size_replicate,h.raw_size]
  · intro J
    rw [h.blank_terminal,h.empty_count]
    rfl
  · exact fun J used => (used.ne' (h.empty_count _)).elim
  · intro J
    rw [h.blank_terminal]
    exact iff_of_false (by decide) fun e => e.1.ne' (h.empty_count _)
  · exact fun i _ => h.blank_terminal i

end GMP.Panels.FrozenChart
