import FastLDMI.TS2.Strip.Step

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Strip

open Pulse (ref read put tab cons roll fmul fadd fsub fneg bind_val bind_time ref_val ref_time
  roll_val roll_le tab_val tab_le test test_val test_time)
open Star (unitVec)
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t D E W : Finset V}
    {f g : V → K} {i j : V} {a b c d : K} {n k : ℕ}

variable {x y z : Rope V K}


/-- The sparse list includes every selected pair, even when both
columns become zero. Its empty tag detects the empty query. -/
structure Valid (B : Matrix V V K) (D : Finset V) (x : Rope V K) : Prop where
  size : x.length ≤ D.card
  empty : x = [] ↔ D = ∅
  twin : D.Nonempty → Twin B D (one x) (two x)

theorem vacant (B : Matrix V V K) : Valid B ∅ [] :=
  ⟨le_rfl,by simp,fun p => (not_nonempty_empty p).elim⟩

theorem seed {u v : V → K} (a : Supp s u) (b : Supp s v) (f : V → K) :
    Supp s (wedge f u v) := by
  intro i z
  simp [wedge,a i z,b i z]

theorem attach (p : Valid B s x) (q : Valid B t y) (a : s.Nonempty) (b : t.Nonempty)
    (u : Broken B s) (v : Broken B t) (m : Cross B s t f g)
    (e : one z = wedge f (one x) (two x)) (r : two z = wedge g (one y) (two y)) :
    Twin B (s ∪ t) (one z) (two z) := by
  have j := p.twin a
  have k := q.twin b
  rw [e,r]
  exact ⟨Supp.mono (seed j.left j.right f) subset_union_left,
    Supp.mono (seed k.left k.right g) subset_union_right,
    m.mix u v (j.rep f) (k.rep g)⟩

end Strip

end
end FastLDMI.TS2
