import GMP.Panels.Schedule.BothSides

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


open Commit

/-- A selected slot withdraws exactly its own incoming-equivalence
class. The two sides of the meeting are separate such classes. -/
def withdrawn (Z : Positions (Row n m)) (r : Row n m) : Prop :=
  ∃ w ∈ sequenceOf Z (k+1), h.same w r

def belongs (J : h.Peak) (r : Row n m) : Prop :=
  ∃ d : h.Draft, h.unpack r = some (.inr d) ∧ d.group = .inl J

theorem belongs_iff (read : h.unpack r = some (.inr d)) :
    h.belongs J r ↔ d.group = .inl J := by
  simp [belongs,read]

theorem source_single {z : ↥h.roots} (read : h.unpack r = some (.inl z)) (same : h.same r w) :
    w = r := by
  have small : (h.word r).kind < 3 := by
    rw [h.word_of read,h.record_kind]
    exact (by decide : (2:ℕ) < 3)
  have m := h.mem_order.mpr same
  rw [h.small_single small] at m
  exact List.mem_singleton.mp m

theorem aligned_at (e : h.unpack r = some (.inr d)) {t : h.Draft}
    (group : t.group = d.group) (step : t.step = d.step) :
    ∃ u, h.unpack u = some (.inr t) ∧ h.same u r := by
  have ready : h.readyAt t.group t.step (second r) := by
    rw [group,step]
    exact h.ready e
  let u := h.loc t.group t.step (second r) t.key
  have read : h.unpack u = some (.inr t) := h.loc_read ready t.exit
  refine ⟨u,read,?_⟩
  rw [same,h.chief_of read,h.chief_of e]
  unfold u
  rw [h.loc_side t.live t.exit,group,step]

end GMP.Panels.FrozenChart

