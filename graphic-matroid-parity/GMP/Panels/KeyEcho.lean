import GMP.Panels.KeyContact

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

namespace Bag

variable {h} (B : h.Bag)


theorem echo (run : Change.Lineage G.matrix s t h.code) (here : B.Here C)
    (kill : h.Killed C) (x : Node n m) :
    ∑ y, C y * h.distant x y =
      ∑ i : ↥B.U, C i.val * if t.block x ≠ t.block i.val then h.spoke x i.val else 0 := by
  let P := fun b => t.block x ≠ b
  let E := h.chop P C
  have area : B.Here E := B.chop_here P here
  have sound (y) : C y * h.distant x y =
      ∑ i, E y * glyph (h.code y) i * h.spoke x i := by
    by_cases sep : t.block x ≠ t.block y
    · dsimp only [E,chop,P,distant]
      rw [ite_eq_left sep,ite_eq_left sep,h.spoke_sound sep,mul_sum]
      exact sum_congr rfl fun _ _ => by ac_rfl
    simp [E,chop,P,distant,sep]
  simp only [sound]
  rw [sum_comm]
  simp only [← sum_mul]
  change (∑ i, h.coefficients E i * h.spoke x i) = _
  simp only [h.concentrate run (B.carrier area) (h.killed_chop P kill)]
  rw [B.original_sum area]
  exact sum_congr rfl fun _ _ => by dsimp only [E,chop,P]; split <;> simp

theorem hear (run : Change.Lineage G.matrix s t h.code) (here : B.Here C)
    (kill : h.Killed C) (z : h.Terminal) :
    ∑ y, C y * h.audible z y =
      ∑ i : ↥B.U, C i.val * h.tone z i.val := by
  simp only [audible,mul_sum]
  rw [sum_comm]
  have unit (x : Node n m) : ∑ y, C y * (h.ordinarySignal z x * h.distant x y) =
      h.ordinarySignal z x * ∑ y, C y * h.distant x y := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ac_rfl
  simp only [unit,B.echo run here kill,tone,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ac_rfl


end Bag
end GMP.Panels.FrozenChart
