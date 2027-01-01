import FastLDMI.Window.Cost.Daily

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

/-! # The labels which remain active through a crossing -/

/-- A nontrivial full group has an active nonhub. Its arms cannot
be assigned the old center of a shortening pin. -/
def Solid (E : Data V K) (z : Trace V) (i : V) :=
  ∃ j, E.hub j = E.hub i ∧ z.on j ∧ E.hub j ≠ j

def solid (E : Data V K) (z : Trace V) : Finset V := by
  classical
  exact univ.filter (Solid E z)

def fixed (C : Clerk V K) (z : Trace V) (E : Data V K) (s : State V K) : Finset V :=
  (live z).filter fun i => C.burst i = false ∧ ¬(E.hub i = i ∧ s.mode i = .full)

def displaced (C : Clerk V K) (z : Trace V) (E : Data V K) (s : State V K) :=
  live z \ fixed C z E s

def fresh (C : Clerk V K) (z : Trace V) (E : Data V K) (s t : State V K) :=
  confirmed t \ fixed C z E s

/-- The previous stage, including the opening records for this call. -/
structure Before (C : Clerk V K) (z : Trace V) (E D : Data V K)
    (g : V → ℕ) (w : V → Record V) : Prop where
  archive : Archive E D (C.plan z E) g w
  source : ∀ i, z.on i → E.c i = 0
  pin : ∀ i, z.on i → C.burst i = true → E.hub i = i

/-- Properties of the next physical table used for accounting. -/
structure After (D : Data V K) (t : State V K) (X : Sheet V K) (g : V → ℕ) (m : ℕ)
    (q : V → ℤ) (E₁ : Data V K) (z₁ : Trace V) (w₁ : V → Record V) (q₁ : V → ℤ) :
    Prop where
  result : Relay.Results D E₁ t g m X.entries z₁ w₁
  bound : ∀ i, g i < m
  src : E₁.c = D.c
  group : ∀ i j, E₁.hub i = E₁.hub j ↔ t.tag i = t.tag j
  stationary : ∀ i, t.mode i = .full → E₁.hub i = t.tag i
  partners : ∀ i, t.mode i = .full → D.c i = 0 → ∃ j, t.tag j = t.tag i ∧ j ≠ i
  pin : ∀ i, Relay.Pin D t i → E₁.hub i = i
  advance : ∀ i j, z₁.on i → q₁ i + q₁ j ≤ q i + q j
  strict : ∀ i j, z₁.on i → q₁ i + q₁ j = q i + q j → ¬z₁.on j ∧ t.mode j ≠ .off

omit [DecidableEq V] [DecidableEq K] in
theorem mem_solid : i ∈ solid E z ↔ Solid E z i := by classical simp [solid]

omit [DecidableEq K] in
theorem mem_fixed : i ∈ fixed C z E s ↔
    z.on i ∧ C.burst i = false ∧ ¬(E.hub i = i ∧ s.mode i = .full) := by
  simp only [fixed,mem_filter,on]

omit [DecidableEq V] [DecidableEq K] in
theorem not_solid (a : z.Ordered E) (b : z.on h) (m : E.hub h = h) : ¬ Solid E z h := by
  rintro ⟨j,k,g,n⟩
  have q := (a.cell j g).resolve_left n
  exact a.passive _ g ((q.symm.trans (k.trans m)).symm ▸ b)

end Bound

end
end FastLDMI.Gliding
