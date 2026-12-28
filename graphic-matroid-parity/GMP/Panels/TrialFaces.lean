import GMP.Panels.TrialSheet
import GMP.Panels.ForcedShape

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

theorem first_read (v : h.Tile) :
    h.unpack (h.position v false) = some v := by
  rw [h.unpack_iff,h.position_side]
  exact ⟨fun e => (Bool.false_ne_true e).elim,rfl⟩

namespace Draft

variable {h}

def left (d : h.Draft) := h.position (.inr d) false
noncomputable def right (d : h.Draft) :=
  h.position (.inr d) (decide (h.age d.exitName = k+1))

variable (d : h.Draft)

theorem left_read : h.unpack d.left = some (.inr d) := h.first_read _

theorem right_read : h.unpack d.right = some (.inr d) := by
  rw [right,h.unpack_iff,h.position_side]
  exact ⟨fun e => h.central_band.mpr (d.ages.2.symm.trans (of_decide_eq_true e)),rfl⟩

theorem same (e : h.age d.exitName ≠ k+1) : d.right = d.left := by
  rw [right,decide_eq_false e]
  rfl

theorem entry_upper (hi : k+1 ≤ h.age d.input) :
    h.upperPort (h.token d.left) = d.input ∧
      h.rank d.left + h.age d.input = 2*k+2 := by
  have small := d.incoming.mpr (by have := d.labels.1; omega)
  have low : Scene.descends h d.left :=
    (Scene.descends_iff d.left_read).mpr ⟨small,h.position_side _ _⟩
  refine ⟨Scene.top_inlet (e := h.token d.left) d.left_read low,?_⟩
  rw [h.degree d.left_read,d.index,min_eq_right (by have := d.labels.1; omega)]
  exact (Nat.add_comm _ _).trans d.labels.1

theorem entry_lower (lo : h.age d.input ≤ k) :
    h.lowerPort (h.token d.left) = d.input ∧ h.rank d.left = h.age d.input := by
  have big := mt d.incoming.mp (by have := d.labels.1; omega)
  have high : ¬ Scene.descends h d.left :=
    fun e => big ((Scene.descends_iff d.left_read).mp e).1
  refine ⟨Scene.bottom_inlet (e := h.token d.left) d.left_read high,?_⟩
  rw [h.degree d.left_read,d.index,min_eq_left (by have := d.labels.1; omega)]

theorem exit_upper (hi : k+1 ≤ h.age d.exitName) :
    h.upperPort (h.token d.right) = d.exitName ∧
      h.rank d.right + h.age d.exitName = 2*k+2 := by
  have high : ¬Scene.descends h d.right := by
    intro e
    obtain ⟨low,side⟩ := (Scene.descends_iff d.right_read).mp e
    have center := Nat.le_antisymm (d.incoming.mp low) hi
    rw [right,h.position_side,decide_eq_true center] at side
    contradiction
  refine ⟨?_,?_⟩
  · rw [Scene.top_outlet (e := h.token d.right) d.right_read high]
    exact congrArg (h.outlet _ _) (h.standard_signal _ _)
  rw [h.degree d.right_read,d.index,min_eq_left (by have := d.labels.1; omega)]
  exact d.labels.1

theorem exit_lower (lo : h.age d.exitName ≤ k) :
    h.lowerPort (h.token d.right) = d.exitName ∧ h.rank d.right = h.age d.exitName := by
  have low : Scene.descends h d.right := by
    rw [d.same (by omega)]
    exact (Scene.descends_iff d.left_read).mpr ⟨d.incoming.mpr (by omega),h.position_side _ _⟩
  refine ⟨?_,?_⟩
  · rw [Scene.bottom_outlet (e := h.token d.right) d.right_read low]
    exact congrArg (h.outlet _ _) (h.standard_signal _ _)
  rw [h.degree d.right_read,d.index,min_eq_right (by have := d.labels.1; omega)]

end Draft
end GMP.Panels.FrozenChart
