import GMP.Panels.Schedule.CutRows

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


open Ancestry

abbrev units (_h : FrozenChart G s t k a) :
    GMP.Panels.Cuts.Inverse.Data := (_h.pack.1.1,_h.charts.2)

theorem unit_code (lt : i < h.charts.2.size)
    (on : GMP.Panels.Cuts.Inverse.active h.units i) :
    ∃ x : Node n m, i = num x ∧ ∃ J j, h.present (.inl J) j ∧ h.scanned J j x := by
  rw [h.raw_size] at lt
  have nz : i ≠ 0 := by
    rintro rfl
    have small : firstId 0 < 2*h.rawSlots.size := by
      rw [h.slot_count]
      unfold firstId numRecords GMP.Tree.capacity
      omega
    change (readAt h.pack.1.1 (firstId 0)).kind = 3 at on
    rw [readAt,h.prepared.rows.contents _ small,GMP.Shell.entry_first] at on
    change (readAt h.rawSlots 0).kind = 3 at on
    rw [h.prepared.physical.primary 0 (by rw [h.positions.size]; exact lt)] at on
    simp only [GMP.Shell.Layout.main,ite_true] at on
    exact (show (0:ℕ) ≠ 3 from by decide) on
  let x := Names.decode n m i
  have eq : i = num x := (num_decode (Nat.pos_of_ne_zero nz) lt).symm
  rw [eq] at on
  obtain ⟨J,j,p,sc,_⟩ := h.unit_decode (x := x) on
  exact ⟨x,eq,J,j,p,sc⟩

theorem rank_eq (A : Array GMP.Shell.Meta) (c : Charts) (x : ℕ) :
    GMP.Panels.Cuts.Inverse.rank (A,c.2) x = (Ancestry.raw c x).rank := rfl

theorem inverse_input :
    GMP.Panels.Cuts.Inverse.Input h.units (numRows n m) (6*GMP.Tree.capacity n m) := by
  constructor
  · intro i lt on
    obtain ⟨x,rfl,_⟩ := h.unit_code lt on
    have := GMP.Search.Names.bound x
    exact ⟨positive x,by unfold numRows numRecords; omega⟩
  · intro i lt
    dsimp only [units] at lt ⊢
    rw [rank_eq _ h.charts]
    rw [h.raw_size] at lt
    exact h.charts_ready.rank_lt lt
  · intro i li j lj same
    dsimp only [units] at li lj same
    simp only [rank_eq _ h.charts] at same
    rw [h.raw_size] at li lj
    exact h.charts_ready.rank_inj li lj same

end GMP.Panels.FrozenChart
