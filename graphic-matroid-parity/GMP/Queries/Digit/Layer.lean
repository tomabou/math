import GMP.Queries.Digit.Simulation

/-!
# Connecting the handlers of a digit level

Both handlers receive genuine notifications from the same run.
All work of descendant handlers appears in the bound.
-/

namespace GMP.Queries.Digit.Dynamic

open GMP.Structures GMP.Structures.Mutations GMP.Cost

abbrev Stage (A S T : Type) := Local A × S × T
abbrev Action (A S : Type) := Handler (Row A) S

variable {A S T R K : Type}
  {up : Action A S} {down : Action (A × A) T}

def distribute (up : Action A S) (down : Action (A × A) T)
    (a : (S × T) × Notice A) : Run (S × T) :=
  Cost.bind (frame (applyPatch up) ((a.1.2,a.2.2),a.1.1,a.2.1)) fun v =>
  frame (applyPatch down) (v.2,v.1)

def cascade (up : Action A S) (down : Action (A × A) T) : Action A (Stage A S T) :=
  fun s =>
  Cost.bind (frame change (s.1.2,s.1.1,s.2)) fun v =>
  frame (distribute up down) (v.2.1,v.1,v.2.2)

section
variable [Field K] [DecidableEq K]

omit [Field K] [DecidableEq K] in
theorem row_scalar (h : Scalar K A) : Scalar K (Row A) := by certify_cost

theorem distribute_checked (a : Scalar K A) (b : Checked K up) (c : Checked K down) :
    Checked K (distribute up down) := by
  certify_cost [patch_checked (row_scalar a) b,patch_checked (row_scalar (.pair a a)) c]

theorem cascade_checked (a : Scalar K A) (b : Checked K up) (c : Checked K down) :
    Checked K (cascade up down) := by
  certify_cost [change_checked a,distribute_checked a b c]

end

abbrev Relation (A S : Type) := S → Multiset (Row A) → Prop

def Holds (M F j N : ℕ) (U : Relation A S) (D : Relation (A × A) T) :
    Relation A (Stage A S T) :=
  fun s y => ∃ xs : List (Row A), (xs : Multiset _) = y ∧ Own M F j N s.1 xs ∧
    U s.2.1 (tips F j N xs) ∧ D s.2.2 (next F j N xs)

variable {M F j N : ℕ} {f : A → List R} {u v : ℕ}
  {U : Relation A S} {D : Relation (A × A) T}

theorem cascade_spec (pos : 0 < F)
    (a : Supports up (Legal M F j N f) U u)
    (b : Supports down (Legal M F (j+1) N (both f)) D v) :
    Supports (cascade up down) (Legal M F j N f) (Holds M F j N U D) (51+3*u+3*v) := by
  refine ⟨fun le ok => ok.shrink le,?_⟩
  rintro ⟨q,s,t⟩ x y c ⟨xs,rfl,own,s0,t0⟩ lx ly e
  obtain ⟨ys,rfl,k,emit⟩ := own.step pos lx ly e
  have h := a.patch s0 (lx.heads pos) (ly.heads pos) emit.1
  have i := b.patch t0 (lx.links pos) (ly.links pos) emit.2
  refine ⟨⟨ys,rfl,k,h.1,i.1⟩,?_⟩
  have := change_cost (q,c)
  simp only [cascade,distribute,frame,Cost.bind]
  dsimp only at h i
  omega

end GMP.Queries.Digit.Dynamic
