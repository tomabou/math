import GMP.Panels.KeyGrade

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


theorem tie_contact (tie : h.level x + h.level y = 2*k+1) :
    Pf.contact h.grid x y = h.distant x y := by
  rw [distant]
  by_cases edge : Adj h.grid.A x y
  · obtain ⟨_,sep,hit⟩ := h.grid_edge.mp edge
    rw [ite_eq_left sep]
    exact (Pf.bit_one edge).trans (Pf.bit_one hit).symm
  rw [show Pf.contact h.grid x y = 0 from Physical.zero edge]
  split
  · next sep => exact (Physical.zero fun e => edge (h.grid_edge.mpr ⟨tie,sep,e⟩)).symm
  rfl

theorem audible_pair (tie : h.age c₁ + h.age c₂ = 2*k+1) :
    (∑ y, h.ordinarySignal c₂ y * h.audible c₁ y) =
    Layout.Ports.form (Pf.contact h.grid) (h.ordinarySignal c₁) (h.ordinarySignal c₂) := by
  simp only [audible,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases l : h.ordinarySignal c₁ x = 0
  · simp [l]
  by_cases r : h.ordinarySignal c₂ y = 0
  · simp [r]
  rw [h.tie_contact (x := x) (y := y) (by
    rw [(h.ordinary_data l).1,(h.ordinary_data r).1,tie]),mul_comm]

theorem now_plate (l : h.future p₁ = false) (r : h.future p₂ = false)
    (tie : h.age (some p₁) + h.age (some p₂) = 2*k+1) :
    h.plate (some p₁) (some p₂) = ∑ y, h.ordinarySignal (some p₂) y * h.audible (some p₁) y := by
  rw [h.audible_pair tie,plate,Matrix.of_apply,ite_eq_left tie]
  simp only [ordinarySignal,l,r]
  unfold future at l r
  rw [expand,full,UMP.Shell.Chain.expanded,Matrix.of_apply,l,r]
  rfl

end GMP.Panels.FrozenChart
