import NR53.LengthBound

/-! Return an actual shortest exchange, or a strict lower bound
for the supplied length cutoff. When b ≥ r, failure certifies
maximum cardinality among all independent selections. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Len
open Finset Ordinary Front Skew Wedge Skew.Hubs
variable {F : Type} [Field F] [DecidableEq F] {x : Ordinary.State F}
  {a : Roster} {d b : ℕ}

def Gain (x : Ordinary.State F) (d : ℕ) (y : Answer) :=
  Augment x.1.matrix (x.1.decode x.2.1) (singles x)
    (x.1.decode y.1) (singles (x.1,y)) ∧ distance (x.1.decode x.2.1) (x.1.decode y.1) = d

structure Report (x : Ordinary.State F) (b : ℕ) (z : ℕ × Answer) : Prop where
  bound : z.1 ≤ b+1
  lower : Floor x z.1
  hit : z.1 ≤ b → Gain x z.1 z.2
  miss : b < z.1 → z.2 = x.2

variable (h : Valid x)
include h

omit [DecidableEq F] in
theorem Report.complete {z} (q : Report x b z) (l : x.1.rows ≤ b) (a : b < z.1) : Best x := by
  apply maximum_of_no_augment h
  intro K T u
  exact (not_lt.mpr (q.lower K T u)) (((width h u.1).trans l).trans_lt a)

end NR53.Len
