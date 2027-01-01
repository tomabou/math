import FastLDMI.MM.Launch

/-! The same execution returns a generalized inverse, row and column rank
profiles, and a count of the selected rows. -/

namespace FastLDMI.MM.Schur
open Expr Matrix Finset

abbrev Flags (m : ℕ) := Fin m → Bool
abbrev Report (F : Type) (m n : ℕ) := Rect F n m × (Flags m × Flags n) × ℕ

variable {F : Type} [Field F] [DecidableEq F] {m n h : ℕ}

def annotate : Expr F (Rect F n m × Flags m × Flags n) (Report F m n) :=
  fst.pair (snd.pair (snd.left.pipe countBits))

def describe (hm : m ≤ width h) (hn : n ≤ width h) :
    Expr F (Rect F m n × Rect F n m) (Report F m n) :=
  let rows := (fst.multiply snd (width_pos h) hm hm hn).pipe diagonal
  let cols := (snd.multiply fst (width_pos h) hn hn hm).pipe diagonal
  (snd.pair (rows.pair cols)).pipe annotate

def report : Entry F (Rect F m n) (Report F m n) m n :=
  fun h hm hn => (snd.pair (solution m n h)).pipe (describe hm hn)

def eliminate (s : Seed) (A : Rect F m n) : Result (Report F m n) :=
  launch s report A

structure ValidReport (A : Rect F m n) (z : Report F m n) : Prop where
  inv : Profile A z.1
  rowFlags : z.2.1.1 = diagonalBits (A*z.1)
  colFlags : z.2.1.2 = diagonalBits (z.1*A)
  rows : RowBasis A z.2.1.1
  cols : RowBasis Aᵀ z.2.1.2
  number : z.2.2 = (univ.filter fun i => z.2.1.1 i = true).card

theorem describe_valid (hm : m ≤ width h) (hn : n ≤ width h)
    {A : Rect F m n} {G : Rect F n m} (hg : Profile A G) :
    ValidReport A ((describe hm hn).val (A,G)) := by
  exact ⟨hg, rfl, rfl, hg.both.1, hg.both.2, count_val (F := F) (diagonalBits (A*G))⟩

theorem report_valid (hm : m ≤ width h) (hn : n ≤ width h)
    (d : Frame h) (A : Rect F m n) :
    ValidReport A ((report h hm hn).val (d,A)) :=
  describe_valid hm hn (solution_profile hm hn d A)

theorem eliminate_valid {s : Seed} (hs : Good s) (A : Rect F m n) :
    ValidReport A (eliminate s A).value := by
  rw [eliminate,launch_eq hs]
  exact report_valid _ _ _ _

end FastLDMI.MM.Schur
