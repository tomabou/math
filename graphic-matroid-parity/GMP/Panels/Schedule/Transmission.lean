import GMP.Panels.Schedule.Report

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


open Commit

variable {ε : Bool} {L : Ledger}

theorem open_lt (used : 0 < B.count (.inl J)) (opn : ¬B.Closed ε J) :
    ε = true ∧ B.height J < k+1 := by
  have notFalse : ε ≠ false := fun eq => opn ⟨used,.inl eq⟩
  have yes : ε = true := Bool.eq_true_of_not_eq_false notFalse
  exact ⟨yes,B.open_t.mp (yes ▸ opn)⟩

theorem report_at (v : B.LedgerOK ε L) (used : 0 < B.count (.inl J))
    (opn : ¬B.Closed ε J) (e : r.val = 2*num (B.anchor J used)) :
    h.report ε L r = (true,h.topID J,B.dueDate J) := by
  obtain ⟨flag,low⟩ := B.open_lt used opn
  have act := B.count_live used
  obtain ⟨kind,owner,age⟩ := h.anchor_kind act (B.scanned_anchor used) e
  rw [rank] at age
  have atLevel : (h.word r).level = B.height J := by
    rw [age,indexLevel,min_eq_left ((h.lower act).mpr ?_),altitude,h.peak_birth]
    · rfl
    rw [lowExit,altitude,h.peak_birth]
    exact low.le
  have off := Bool.eq_false_iff.mpr (mt (v.closed J).mp opn)
  have active : (h.report ε L r).1 = true := by
    rw [h.report_on,owner]
    exact ⟨flag,kind,off,(v.name J used).trans e.symm⟩
  refine Prod.ext active ?_
  rw [report,GMP.Panels.Cuts.signal]
  simp only [owner,atLevel,B.dueDate_active used,e,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rfl

end Bag

end GMP.Panels.FrozenChart
