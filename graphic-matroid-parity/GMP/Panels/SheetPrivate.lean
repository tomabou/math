import GMP.Panels.Sheet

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

open UMP.Shell.Chain

theorem input_link (gt : 1 < j) (nz : h.plate (h.inlet g j) c₁ ≠ 0) :
    ∃ C, c₁ = h.outlet g (j-1) C := by
  have hit : h.expand (h.inlet g j) c₁ ≠ 0 := by
    rw [plate,Matrix.of_apply] at nz
    split at nz
    · exact nz
    contradiction
  have later : j-1 ≠ 0 := by omega
  rcases c₁ with _ | i | e | s
  · exact False.elim (hit rfl)
  · simp [expand,inlet,Face.Stair.full,expanded,UMP.Shell.Chain.later,later,forced] at hit
  · obtain ⟨u,d,C⟩ := e
    simp [expand,inlet,Face.Stair.full,expanded,UMP.Shell.Chain.later,later,forced,prev] at hit
    obtain ⟨rfl,eq⟩ := hit
    exact ⟨C,by rw [outlet,show j-1-1 = d by omega]⟩
  simp [expand,inlet,Face.Stair.full,expanded,UMP.Shell.Chain.later,later,forced] at hit

theorem input_one (live : h.present g j) (gt : 1 < j) (C : SignalSpace n m) :
    h.plate (h.inlet g j) (h.outlet g (j-1) C) = 1 := by
  have cap := h.extent live
  have pair : h.age (h.inlet g j) + h.age (h.outlet g (j-1) C) = 2*k+1 := by
    rw [h.age_in live.2.1,h.age_out (by omega)]
    unfold inAltitude altitude
    omega
  rw [plate,Matrix.of_apply,ite_eq_left pair]
  simp [expand,inlet,outlet,Face.Stair.full,expanded,later,
    show j-1 ≠ 0 by omega,forced,prev,show j-1-1+1 = j-1 by omega]

theorem link_out {d e : h.Draft} (gt : 1 < d.step)
    (nz : h.plate d.input e.output ≠ 0) :
    e.group = d.group ∧ e.step+1 = d.step := by
  obtain ⟨C,eq⟩ := h.input_link gt nz
  simp [Draft.output,outlet] at eq
  have lo := e.live.2.1
  exact ⟨eq.1,by omega⟩
end GMP.Panels.FrozenChart

