import GMP.Panels.Schedule.FiledOut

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


/-- A permission change carries the owner, the new anchor level
and the Euler number of the new anchor. -/
def report (ε : Bool) (L : Ledger) (r : Row n m) :=
  GMP.Panels.Cuts.signal ((ε,L),h.charts.2) (h.word r) r.val

theorem report_on {ε : Bool} {L : Ledger} :
    (h.report ε L r).1 = true ↔ ε = true ∧ (h.word r).kind = 3 ∧
      (terminal L (h.word r).shell).2.2 = false ∧
      (terminal L (h.word r).shell).2.1 = r.val := by
  simp [report,GMP.Panels.Cuts.signal,and_assoc]

theorem anchor_print (l : h.present (.inl J) j) (sc : h.scanned J j x)
    (e : r.val = 2*num x) :
    h.unpack r = some (.inr ⟨.inl J,j,some x,l,sc⟩) := by
  have p : h.readyAt (.inl J) j false := ⟨l,fun ok => (Bool.false_ne_true ok).elim⟩
  have cp : h.copy (.inl J) j (some x) := sc
  have loc : r = h.loc (.inl J) j false (some x) := by
    apply Fin.ext
    rw [e,h.loc_value l cp]
    rfl
  rw [loc]
  exact h.loc_read p cp

theorem anchor_kind (l : h.present (.inl J) j) (sc : h.scanned J j x)
    (e : r.val = 2*num x) :
    (h.word r).kind = 3 ∧ (h.word r).shell = h.topID J ∧
    h.rank r = h.indexLevel (.inl J) j := by
  have read := h.anchor_print l sc e
  rw [h.degree read]
  refine ⟨?_,(h.shell_info l (q := some x) sc read).2.1,rfl⟩
  rw [h.word_of read,h.record_kind]
  rfl

end GMP.Panels.FrozenChart
