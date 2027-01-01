import FastLDMI.Blocking.Pipe.Scalar.Screen

/-! A stored predecessor is either a local point or a block of an earlier slab. The upper-bound invariant makes no assertion about entries on inaccessible rows. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open Activation Pointer
namespace Mosaic
variable {N ℓ steps group width height : ℕ}
  {i' j' : Fin N} {row col : Fin n} {lane : Fin ℓ}
  {P R S T H Z : Finset (Fin N)}
  {M : Table N K} {p q χ : CursorMap n}

variable {l : Layout n ℓ N} {D : Finset (Fin ℓ)}

structure Keys (n : ℕ) where
  here : CursorMap n
  far : CursorMap n

def home (l : Layout n ℓ N) (M : Table N K) (R : Finset (Fin N))
    (v : Fin ℓ) (j i : Fin n) :=
  l.site v i ∈ R ∧ M (l.site v j) (l.site v i) ≠ 0

def away (l : Layout n ℓ N) (M : Table N K) (R : Finset (Fin N))
    (v : Fin ℓ) (j : Fin n) (i : Fin N) :=
  i ∈ R ∧ l.block i < v ∧ M (l.site v j) i ≠ 0

structure Ceiling (l : Layout n ℓ N) (M : Table N K) (R : Finset (Fin N))
    (v : Fin ℓ) (width : ℕ) (b : Keys n) (j : Fin n) : Prop where
  inside : ∀ i, home l M R v j i → i.val < b.here j
  outside : b.here j = 0 → ∀ i, away l M R v j i → chunkIndex width i < b.far j

structure Tight (l : Layout n ℓ N) (M : Table N K) (R : Finset (Fin N))
    (v : Fin ℓ) (width : ℕ) (b : Keys n) (j : Fin n) : Prop
    extends Ceiling l M R v width b j where
  point : b.here j ≠ 0 → ∃ i, home l M R v j i ∧ b.here j = i.val+1
  block : b.here j = 0 → b.far j ≠ 0 →
    ∃ i, away l M R v j i ∧ b.far j = chunkIndex width i+1

structure Bounded (steps : ℕ) (b : Keys n) : Prop where
  localBound : Below b.here
  remoteBound : ∀ j, b.here j = 0 → b.far j ≤ steps

end Mosaic

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
