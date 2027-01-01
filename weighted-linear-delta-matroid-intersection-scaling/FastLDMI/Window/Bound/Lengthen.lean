import FastLDMI.Window.Bound.Priority

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {h : V} {o : Option (Option V)}
variable {w : V → Record V} {keep : V → Bool} {b₀ : Record V}

namespace Bound
open Cost
variable {X : Sheet V K} {E₁ : Data V K} {z₁ : Trace V} {w₁ : V → Record V} {q₁ : V → ℤ}

variable (a₀ : Before C z E D g w) (x₀ : Checkpoint C z E M q c p κ s t y w g keep X)
  (a₁ : After D t X g m q E₁ z₁ w₁ q₁)

include x₀ a₁

theorem pin_transmit (v : i ∈ fixed C z E s) (l : t.mode j = .pin)
    (u : s.stamp i ≤ (X.entries (D.hub j)).cut) :
    z₁.stamp i ≤ (w₁ (E₁.hub j)).cut := by
  have a := x₀.context.valid
  have k := a.shape.star j
  have h : Relay.Pin D t (D.hub j) :=
    ⟨a.facts.prop.fix j,(State.has_tag k).1.trans l⟩
  have y := carry x₀ v
  have r : E₁.hub j = D.hub j :=
    ((a₁.group _ _).mpr k.symm).trans (a₁.pin _ h)
  rw [r,(a₁.result.pin _).cut,if_pos ⟨h.hub,h.pin⟩,a₁.stamp,
    (schedule_ok x₀.closed a₁.bound).normal _ y.1.unchanged]
  change dilate m (t.stamp i) ≤ _
  rw [x₀.final.persists.stamp _ y.2.1]
  exact (dilate_mono m).monotone u

theorem new_pin (v : Credit E₁ z₁ w₁ q₁ i j)
    (n : q i + q j = 0) :
    q₁ i + q₁ j = 0 ∧ D.c j = 0 ∧ t.mode j = .pin ∧
      (w₁ (E₁.hub j)).cut < z₁.stamp i := by
  have e := a₁.advance i j v.1
  have k := v.2.resolve_left (not_lt.mpr (e.trans n.le))
  obtain ⟨u,g⟩ := a₁.strict _ _ v.1 (k.1.trans n.symm)
  obtain ⟨x,y,z⟩ := k.2.resolve_left u
  rw [a₁.src] at y
  have r : t.mode j ≠ .full := fun p => x (a₁.changed x₀.closed _ p y)
  exact ⟨k.1,y,by cases t₀ : t.mode j <;> first | rfl | exact (g t₀).elim | exact (r t₀).elim,z⟩

theorem not_charged (v : i ∈ fixed C z E s) (w₂ : Credit E₁ z₁ w₁ q₁ i j)
    (d : Delayed D s q (headCut C y keep w) i j) : False := by
  have l := new_pin x₀ a₁ w₂ (by rw [d.2.2.2];omega)
  apply l.2.2.2.not_ge
  apply pin_transmit x₀ a₁ v l.2.2.1
  obtain ⟨_,_,_,e⟩ := x₀.prior
  rw [x₀.dormant _ (e.book.opens.lifted.fix j)
    ((State.has_tag (e.clean.valid.shape.star j)).1.trans d.1)]
  exact e.clean.valid.book.bound (some i)

end Bound

end
end FastLDMI.Gliding
