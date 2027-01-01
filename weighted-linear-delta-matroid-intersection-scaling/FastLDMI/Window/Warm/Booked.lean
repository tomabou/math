import FastLDMI.Window.Warm.ExtendMark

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

/-! # All data for one old-order scan -/

namespace Clerk
def burst (C : Clerk V K) (i : V) := (C.sheets (C.past.hub i)).isSome
def grants (C : Clerk V K) (z : Trace V) (i : V) := (C.issue z i).value.toFinset
def plan (C : Clerk V K) (z : Trace V) (E : Data V K) := z.roster E C.value (C.grants z)

omit [Fintype V] in
theorem stay (i : V) (z : Trace V) (a : C.burst i = false) :
    (C.issue z i).value = [i,z.target i] := by
  unfold issue
  have b : C.sheets (C.past.hub i) = none := by
    unfold burst at a; cases e : C.sheets (C.past.hub i) <;> simp_all
  rw [b]

omit [Fintype V] in
theorem couple (i : V) (z : Trace V) (a : C.burst i = false) :
    C.grants z i = {i,z.target i} := by simp [grants,stay i z a]

end Clerk

structure Booked (C : Clerk V K) (z : Trace V) (E D : Data V K) (κ : ℕ) : Prop where
  now : C.now.Serves D κ
  past : C.past.Serves E κ
  ordered : z.Ordered E
  opens : z.Opens E D C.value
  offered : z.Offered E D C.value (C.grants z)
  protect : ∀ i, C.burst i = false → D.hub i = E.hub i ∧ C.value i = 0
  outward : ∀ i, E.hub (D.hub i) = E.hub i
  fixed : ∀ i, z.on i → ∀ j ∈ C.grants z i, D.hub j ∈ C.grants z i

namespace Booked
variable (h : Booked C z E D κ)
include h

theorem ready : (C.plan z E).Ready D := h.ordered.ready h.opens h.offered

theorem same (m : E.hub i = E.hub j) : C.burst i = C.burst j := by
  simp only [Clerk.burst,h.past.hub,m]

theorem member (x : z.on i) (a : C.burst i = false) : i ∈ C.grants z i := by
  rw [Clerk.couple i z a]; simp

theorem clean (a : C.burst i = false) (x : z.on i) :
    (C.plan z E).read i = unitVec K i := by
  ext j
  have e : (if i = E.hub j then C.value j else 0) = 0 := by
    split
    · rename_i y
      have b := h.same (i := j) (j := i) (by rw [y,h.opens.proper.fix])
      exact (h.protect _ (b.trans a)).2
    rfl
  simp only [Clerk.plan,Trace.roster,Trace.read,x,if_true,e,add_zero]
  by_cases b : i = j
  · subst j; simp [unitVec]
  simp [unitVec,b,Ne.symm b]

end Booked

end
end FastLDMI.Gliding
