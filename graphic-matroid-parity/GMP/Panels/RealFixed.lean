import GMP.Panels.RealDirectory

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

namespace Scene

variable {h} (P : h.Scene) {e f : h.Badge}

open Commit

theorem fixed_entry (live : P.on r) (high : 3 ≤ (h.word r).kind)
    (mem : w ∈ P.peers r) (b : Bool) (side : b = true ↔ descends h r) :
    strand P.physical.A (!b) (h.realToken w) = strand P.physical.A (!b) (h.token r) := by
  obtain ⟨same,next⟩ := (P.peers_mem live).mp mem
  have own : P.on (h.realToken w).row := by rw [h.real_row]; exact next
  have valid : r ∈ P.peers (h.realToken w).row := by
    rw [h.real_row,← P.peers_equal live next same]
    exact P.peers_self _
  have up := h.shell_rank ((h.high_iff same).mp high)
  obtain ⟨d,read⟩ := h.unpack_draft up
  have raw : h.unpack (h.realToken w).row = some (.inr d) := by rw [h.real_row]; exact read
  have orientation : b = true ↔ descends h (h.realToken w).row := by
    rw [h.real_row,side,same_descend same]
  cases b
  · exact funext fun i => (P.peer_bottom own raw (mt orientation.mpr Bool.false_ne_true) valid i).symm
  exact (P.peer_top own raw (orientation.mp rfl) valid).symm

theorem series_score (permission : P.Permission) (live : P.on r) (high : 3 ≤ (h.word r).kind)
    (b : Bool) (side : b = true ↔ descends h r) (i : h.Badge) :
    strand P.physical.A b (h.realToken r) i =
      ∑ w ∈ P.peers r, P.score r w * P.trial b w i := by
  obtain ⟨d,read⟩ := h.unpack_draft (h.shell_rank high)
  have own : P.on (h.realToken r).row := by rw [h.real_row]; exact live
  have level : 3 ≤ (h.word (h.realToken r).row).kind := by rw [h.real_row]; exact high
  have raw : h.unpack (h.realToken r).row = some (.inr d) := by rw [h.real_row]; exact read
  have orientation : b = true ↔ descends h (h.realToken r).row := by rw [h.real_row,side]
  rw [P.trial_decompose permission own level raw b orientation,h.real_row]
  apply sum_congr rfl
  intro w _
  rw [P.score_eq live read w,h.real_encoding read]

end Scene

end GMP.Panels.FrozenChart
