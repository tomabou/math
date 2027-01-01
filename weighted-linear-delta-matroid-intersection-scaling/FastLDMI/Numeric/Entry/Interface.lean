import FastLDMI.Numeric.Entry.Tasks

/-!
# Physical preconditions for the entry programs

There are no inter-digit correctness or potential hypotheses. A new
physical store must accept a locally priced initial matrix, and release
must expose its boundary data. All operations have actual input,
result and time in their execution graph.
-/

open Finset LDMI Sum

namespace FastLDMI.Numeric.Entry.StorageOps

open Code Scaling Dispatch

abbrev Matrix (m i : ℕ) (K : Type) := Mat (Axes (Fin (width m i)) (Fin i)) K

variable {X K : Type} {m i : ℕ} [Field K]

/-- The three time allowances refer only to physical table maintenance.
The scalar construction, permutation and padding are charged elsewhere. -/
structure Spec (C : StorageOps m i K X) (E : ChartEngine m i K X)
    (u α build extract query : ℕ) : Prop where
  det : C.Determinate
  engine : Deterministic E.op
  positive : 0 < E.n
  fits : width m i ≤ E.n
  mount : ∀ {S : Seed m i K} {b : Fin i → ℤ} {F g},
    S.Cert F (marked b (fun _ => Driver.reset E.n)) g → (∃ s, F s) →
    let l := Driver.reset E.n
    let c := marked b (fun _ => l)
    ∃ x, Task.Under C.mount (S,l,c) x build ∧
      E.views.face x = S.face l c ∧ E.views.ok S.tree x ∧ E.System S.mat b ∧
      Nonempty (E.Payment S.mat b ⟨S.tree,x⟩ u (α * E.n * E.data.M))
  forest : ∀ {A : Matrix m i K} {b y}, E.FinishedDigit A b y →
    ∃ P, Task.Under C.forest y.raw P extract ∧ P.Represents (E.face y)
  read : ∀ {A : Matrix m i K} {b y}, E.FinishedDigit A b y →
    ∃ bits, Task.Under C.read y.raw bits query ∧ Scaling.support bits = (E.face y).origin

variable {C : StorageOps m i K X} {E : ChartEngine m i K X}
    {u α build extract query : ℕ} {S : Seed m i K} {b : Fin i → ℤ}
    {F : Finset (Fin i) → Prop} {g : ℤ}

theorem Spec.prepare (s : C.Spec E u α build extract query)
    (h : S.Cert F (marked b (fun _ => Driver.reset E.n)) g) (ok : ∃ d, F d) :
    let l := Driver.reset E.n
    let c := marked b (fun _ => l)
    ∃ x, Task.Under C.mount (S,l,c) x build ∧ E.Prepared F S.mat b ⟨S.tree,x⟩ u α ∧
      g ≤ (E.snap ⟨S.tree,x⟩).potential b := by
  obtain ⟨x,run,view,good,sys,pay⟩ := s.mount h ok
  refine ⟨x,run,⟨h.family,sys,⟨good,?_⟩,?_,pay⟩,?_⟩
  · unfold Engine.face
    rw [view]
    exact h.valid ok b _ rfl
  · intro j
    unfold Engine.face
    rw [view]
    rfl
  · unfold Engine.snap Engine.face
    rw [view]
    exact h.potential _ _

end FastLDMI.Numeric.Entry.StorageOps
