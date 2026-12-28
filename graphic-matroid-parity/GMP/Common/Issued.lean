import GMP.Common.Column

/-!
# Issued rows, including inactive and private positions
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {C E : SignalSpace n m}
  {V : Node n m → SignalSpace n m} {J K : h.Peak} {p : h.Loose} {g : h.Group}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

namespace Bag

variable {h} (B : h.Bag) {ε : Bool} {R : ℕ → Node n m}

theorem labelled_active (run : Change.Lineage G.matrix s t h.code) (index : h.IndexedBy R)
    (rank : h.rank r = d+1) (on : B.sense ε r) : B.Labelled R d r (h.turned r) := by
  obtain ⟨D,read⟩ := h.unpack_draft (r := r) (by omega)
  simp only [turned,read]
  by_cases low : Scene.descends h r
  · rw [ite_eq_left low]
    exact B.basic _ _ _ (h.entry_point run _ _)
  rw [ite_eq_right low]
  rcases D with ⟨J|p,j,q,live,copy⟩
  · cases q with
    | none => exact B.basic _ _ _ (h.vacant_point J j)
    | some x =>
      have e := (B.at_draft read).mp on
      have permit := (e.2 J rfl).2 x rfl
      have high : h.High J d r := ⟨⟨_,read,rfl⟩,rank,low⟩
      have eq := h.exit_grade read low
      change h.rank r + (h.birth (.inl J) + j) = 2*k+2 at eq
      rw [h.peak_birth] at eq
      change h.scanned J j x at copy
      have lvl : d + h.level x = 2*k+1 := by rw [copy.2.2]; omega
      exact B.paired_label index high copy lvl permit live.2.1
  exact B.basic _ _ _ (h.loose_point run p j)

theorem labelled (ε : Bool) (run : Change.Lineage G.matrix s t h.code) (index : h.IndexedBy R)
    (rank : h.rank r = d+1) : B.Labelled R d r (B.currentColumn ε r) := by
  rw [currentColumn,← h.turned_eq rank]
  split
  · next on => exact B.labelled_active run index rank on
  exact B.basic _ _ _ h.one_zero

end Bag
end GMP.Panels.FrozenChart
