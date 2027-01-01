import WLMI.FieldHeight.Sampling
import WLMI.Height.Generated

/-!
# Fraction expressions for all retained dictionaries

Includes dummy columns, the selected alphabet and the actual bounded
programs at every recursive transition. An unsuccessful lift may restore
its parent. The expression annotation has no factor for the recursion
depth, and does not depend on any numerical input magnitude.
-/
noncomputable section
namespace WLMI.FieldHeight
open Height WLMI.Uniform WLMI.Flag Scalar Gauss
variable {r n l R d : ℕ} {A B : Tab ℚ r n} {s z : Alphabet ℚ l}
    {x : Dummy.Points r} {D : Dictionary ℚ R}

def padded (A B : Tab ℚ r n) (x : Dummy.Points r) (w : Wt (Dummy.size r n)) :
    Input ℚ r (Dummy.size r n) :=
  (Dummy.side true x A,Dummy.side false x B,w)

def pathCost (n r R j : ℕ) := inputBudget 1 j (Dummy.size r n) r R 0 + j

theorem base_path {j : ℕ}
    (h : ProgramPath (Matrix.of (Dummy.side true x A)) (Matrix.of (Dummy.side false x B))
      R s z D)
    (hs : Letters (syntaxGauge (Source A B)) (letter s) j) :
    D.each (Fraction (Source A B) (pathCost n r R j)) := by
  obtain ⟨ha,hb⟩ := source_tables A B
  exact (h.padded ha hb hs).each fun _ ht => table_fraction ht () ()

theorem first_path
    (h : ProgramPath (Matrix.of (Dummy.side true x A)) (Matrix.of (Dummy.side false x B))
      R (radix ℚ l) z D) :
    D.each (Fraction (Source A B) (pathCost n r R (2*l))) :=
  base_path h (binary _ _)

theorem second_path {w : Wt (Dummy.size r n)} {v : Coins r (Dummy.size r n)}
    (h : ProgramPath (Matrix.of (Dummy.side true x A)) (Matrix.of (Dummy.side false x B))
      R (randomWord l (padded A B x w) v) z D) :
    D.each (Fraction (Source A B)
      (pathCost n r R (l*(1+1+(r*Dummy.size r n+r*Dummy.size r n)+1)+l))) := by
  obtain ⟨ha,hb⟩ := source_tables A B
  exact base_path h (masked (x:=padded A B x w) (ha.dummy true x) (hb.dummy false x) v l)

variable {c : Uniform.Ticket d} {E : Type} [Field E] [Algebra ℚ E] [NeZero d]

def extCost (d n r R l : ℕ) :=
  expanded d (inputBudget 1 l (Dummy.size r n) r R (stepCost d+d) + l)

theorem third_path (g : Generator ℚ E c) [DecidableEq (FieldVec g.b)] (hl : l ≤ d)
    {z : Alphabet (FieldVec g.b) l} {D : Dictionary (FieldVec g.b) R}
    (h : ProgramPath ((Matrix.of (Dummy.side true x A)).map (inclusion g.b))
      ((Matrix.of (Dummy.side false x B)).map (inclusion g.b)) R (letters g.b hl) z D) :
    D.each (fun y => ∀ k, Fraction (Source A B) (extCost d n r R l) (load y k)) := by
  obtain ⟨ha,hb⟩ := source_tables A B
  have ht := (h.bound (lift_table g (ha.dummy true x)) (lift_table g (hb.dummy false x))
    (letter_height _ g hl)).2
  exact ht.each fun _ hu k => coordinate_fraction hu () () k

end WLMI.FieldHeight
