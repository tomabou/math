import GMP.Panels.RealDay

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

namespace Day

variable {P} {bits : Array Bool} {Z : Positions (Row n m)} (Y : P.Day Z)
include Y

omit Y in
theorem surveyable (fit : P.signals bits) (ok : P.extant i r) :
    Surveyable (h.book bits) r (h.order r) P.virtual.level i (P.peers (h.realToken r).row) := by
  rw [h.real_row]
  refine ⟨fun hard => ?_,P.signals_family fit ok.1,
    fun w mw => (P.peers_rank mw).trans ok.2⟩
  rw [Book.simple,h.book_info] at hard
  exact h.book_lists bits (Nat.le_of_not_gt hard)

theorem survey (fit : P.signals bits) (stable : P.Supported) :
    CanSurvey (P.copies stable) Y.track.path (h.book bits) h.order Z := by
  intro i hi
  obtain ⟨l,r⟩ := Y.current hi
  exact ⟨surveyable fit l,surveyable fit r⟩

theorem slot_on (e : i < 2*(k+1+1)) : P.extant (i/2) (slots Z i) := by
  obtain ⟨l,r⟩ := Y.current (i := i/2) (by omega)
  unfold slots
  split
  · exact l
  exact r

theorem available {r : Row n m} (mem : r ∈ sequenceOf Z (k+1)) : P.on r := by
  obtain ⟨i,mi,rfl⟩ := List.mem_map.mp mem
  exact (Y.slot_on (List.mem_range.mp mi)).1

end Day
end Scene

end GMP.Panels.FrozenChart
