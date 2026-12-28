import GMP.Panels.FrozenArmPairs
import GMP.Panels.HiddenLog

/-!
# The complete support at a canonical exit
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}

include h

theorem log : ∃ ps, Log (Set.range (embed m n (2*m+n+1)))
    (chartAt G.matrix s (2*m+n)) t ps := by
  have proof := Reverse.execute_paired h.hs (Nat.le_add_right _ n) k
  rw [h.done] at proof
  obtain ⟨ds,_,hist⟩ := proof
  exact ⟨_,hist⟩

theorem live : t.LiveSlots := by
  obtain ⟨_,tr⟩ := h.ok.1.2.2.2
  exact (State.LiveSlots.trace (Reverse.setup_bank (Nat.le_add_right _ _))
    (fun y hy => (Reverse.setup_lines.distinct y hy).symm) tr).1

end GMP.Panels.FrozenChart

namespace GMP.Panels.FrozenChart.Arm

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {x : Node n m}
  {q : List (Node n m)} (p : h.Arm i x q)
  {e : Node n m × Node n m}

include p

theorem hidden : Hidden t q.toFinset (h.zone i (h.active i x)) := by
  obtain ⟨ps,hist⟩ := h.log
  exact Hidden.of_log hist (history_core _ h.ok).bi p.included (fun _ => p.both) p.only
    (fun _ me mz _ m => p.away me mz _ (List.mem_cons_of_mem _ (List.mem_toFinset.mp m)))

theorem covered : HasCover t.A ((h.zone i (h.active i x)).erase x) :=
  (p.hidden.delete (List.mem_toFinset.mpr p.endpt)).extend p.cover

theorem unique : Rigid t ((h.zone i (h.active i x)).erase x) :=
  (p.hidden.delete (List.mem_toFinset.mpr p.endpt)).rigid (history_core _ h.ok).bi p.rigid

theorem upper {y} (scan : t.Listed y) (openPos : ¬t.Sealed y)
    (mem : y ∈ h.zone i (h.active i x))
    (cover : HasCover t.A ((h.zone i (h.active i x)).erase y)) :
    (config G.matrix s).rank t y ≤ (config G.matrix s).rank t x := by
  have off : ∀ e ∈ t.dummy, y ≠ e.1 :=
    fun e me eq => openPos (eq.symm ▸ (h.tips _ me).2.1)
  obtain ⟨my,rest⟩ := p.hidden.exposed (history_core _ h.ok).bi off mem cover
  exact p.earlier _ (List.mem_toFinset.mp my) (h.live _ scan) rest

end GMP.Panels.FrozenChart.Arm
