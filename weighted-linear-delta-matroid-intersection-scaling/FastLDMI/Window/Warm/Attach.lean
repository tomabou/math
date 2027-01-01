import FastLDMI.Window.Warm.Booked

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l w : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}

open Polar Port Arbor
variable {x : Store V K} {t : Finset V} {z : Trace (H V)} {C : Clerk (H V) K}

theorem Award.fixed {A : Finset (H V)} {i : H V} (d : Award x t z i A)
    (w : Frontier x t z) (o : z.on i)
    (j : H V) (a : j ∈ A) : (display (release x) t).hub j ∈ A := by
  have y := d.owned w.arrival w.ordered o a
  cases d with
  | stay n =>
    rw [(w.arrival.sealed_eq (j := j) (by rw [y]; exact n)).1,y]
    rcases w.ordered.cell _ o with b|b <;> rw [b] <;> simp
  | openAt =>
    apply spread_mem.mpr
    left
    rcases spread_mem.mp a with ⟨k,m,rfl⟩|g
    · exact ⟨k,m,(w.opens.lifted.fix k).symm⟩
    exact ⟨j,g,rfl⟩

theorem Clerk.Accurate.booked (a : C.Accurate x t κ) (w : Frontier x t z) :
    Booked C z (display x t) (display (release x) t) κ := by
  have d : ∀ i, z.on i → Award x t z i (C.grants z i) :=
    fun i o => (a.grant i w o).2.2.2
  refine ⟨a.now,a.past,w.ordered,?_,?_,?_,w.arrival.outward,
    fun i o => (d i o).fixed w o⟩
  · rw [a.value]; exact w.opens
  · rw [a.value]; exact w.arrival.offered w.ordered w.covers w.opens d
  intro i b
  have y : C.past.hub (C.past.hub i) = C.past.hub i := by
    rw [a.past.hub]; exact w.opens.proper.fix _
  have m := a.file _ y
  unfold Clerk.burst at b
  have n : C.sheets (C.past.hub i) = none := by
    cases e : C.sheets (C.past.hub i) <;> simp_all
  rw [n,a.past.hub] at m
  rw [a.value]
  have o : ∀ j, Filing x t j none → sealedHere x j := by
    intro j g; cases g with | same e => exact e
  exact w.arrival.sealed_eq (o _ m)

end
end FastLDMI.Gliding
