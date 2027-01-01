import FastLDMI.Blocking.Pipe.Series.Reach

/-! The rectangular support selected from the full anticipated schedule uses only labels coexisting at that ticket. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

variable {V W D K : Type} [Field K] [DecidableEq K]
    {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
    {θ : MM.Kernels} {u v : Fin N} {S P T R U H : Finset (Fin N)} {φ ψ : Fin N → Fin N}

namespace Active
variable {L H J : Finset (Fin N)} {A B E : Table N K} {a b : Fin N → K}

structure At (A : Table N K) (L S H : Finset (Fin N)) (x y : Fin N → K) : Prop
    extends Prefix A S L H where
  left : Blank (L \ H) x
  right : Blank (L \ H) y

namespace At
variable (p : At A L S H a b)
include p

theorem local_support (o : Tri A) (w : Works A S P a b) (m : P ⊆ L) : P ⊆ H := by
  by_contra e
  obtain ⟨i,n,u⟩ := (P \ H).exists_max_image id (sdiff_nonempty.mpr e)
  obtain ⟨d,g⟩ := mem_sdiff.mp n
  have j := mem_sdiff.mpr ⟨m d,g⟩
  have y (q : Fin N → K) : LDMI.basis i ⬝ᵥ q = q i := by simp [dotProduct,LDMI.basis]
  have v (r) (h : r ∈ P \ S) : LDMI.basis i ⬝ᵥ A r = 0 := by
    rw [y]
    by_cases z : r ∈ H
    · exact p.cut _ (mem_sdiff.mpr ⟨z,(mem_sdiff.mp h).2⟩) i j
    exact o r i (u r (mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,z⟩))
  have s : Supp P (LDMI.basis i : Fin N → K) := by
    intro l t
    have q : l ≠ i := fun z => t (z.symm ▸ d)
    simp [LDMI.basis,q,Ne.symm q]
  have z := w.2 _ s v ((y a).trans (p.left _ j)) ((y b).trans (p.right _ j)) i
  simp [LDMI.basis] at z

theorem optimal (o : Tri A) (r : Mosaic.PathSet A L S R) (w : Best A S R P a b) :
    Best A S H P a b := by
  refine ⟨p.local_support o w.2.1 (w.1.trans r.2.1),w.2.1,?_⟩
  exact fun _ g y => w.2.2 _ (visible o y (g.trans p.sub) r) y

theorem closed (o : Tri A) (r : Mosaic.PathSet A L S R) (w : Closed A S R a b) :
    Closed A S H a b := fun _ g y => w _ (visible o y (g.trans p.sub) r) y

end At

end Active

end
end FastLDMI.Blocking.Tree
