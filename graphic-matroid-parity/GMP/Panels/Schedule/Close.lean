import GMP.Panels.Schedule.Accumulated
import GMP.Panels.Schedule.DirectApply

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

namespace Bag

variable {h} (B : h.Bag)

open Commit GMP.Shell.Close
open scoped symmDiff

namespace LedgerOK

variable {B} {ε : Bool} {L : Ledger} (paid : B.LedgerOK ε L)
include paid


theorem all_peaks (y : Fin m) :
    y ∈ effects h.value a.positions L L.size ↔ y ∈ B.proposal ∧ y ∉ h.loose := by
  rw [paid.aggregate]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨J,g,_⟩ mem
    have q := (h.group_loose ⟨y,mem⟩).mpr (rfl : y = y)
    rw [g] at q
    cases q
  intro off
  cases g : h.group y with
  | inl J => exact ⟨J,rfl,paid.inside J⟩
  | inr p => exact (off (((h.group_loose p).mp g).symm ▸ p.property)).elim

theorem all_records : B.directs ∆ effects h.value a.positions L L.size = B.proposal := by
  ext y
  rw [mem_symmDiff,paid.all_peaks,directs,mem_inter]
  tauto

theorem result :
    let out := GMP.Shell.Close.run ((a.positions,L),a.gates,B.interim)
    out.1 = GMP.mask (s ∆ B.proposal) ∧
      out.2 ≤ 26+14*m+64*GMP.Tree.capacity n m := by
  obtain ⟨val,price⟩ := GMP.Shell.Close.run_spec h.gate_ok paid.safe (s ∆ B.directs)
  rw [symmDiff_assoc,paid.all_records] at val
  have size : a.gates.size = GMP.Tree.capacity n m := Routes.Paths.Data.capacity h.image
  rw [paid.size,size] at price
  exact ⟨val,le_trans price (by omega)⟩

end LedgerOK

end Bag

end GMP.Panels.FrozenChart

