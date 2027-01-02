import NR15.Canvas.Fill

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Canvas

open NR53 NR53.Nested NR53.Nested.Grove Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {w : Grove} {i j k n h t r : ℕ} {s : ℝ} {x : Book F}
  {C G : Grid F}
variable {b : Strip} {z : ι → Grove.Request F} {p : ι → ℕ}

def price (s : ℝ) (b : Strip) := b.load + wideTime s b.d b.d
def pieceCost (s : ℝ) (w : Grove) (t : ℕ) := price s (w.piece t) + (w.count+1:ℝ)

theorem flat (s : ℝ) (b : Strip) : b.load ≤ price s b :=
  le_add_of_nonneg_right (by unfold wideTime; positivity)

theorem pay_emit (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (z : ι → Strip.Request F) (a : ∀ i, 0 < (z i).1.len) :
    Paid F z (fun i => emit (z i).1 (z i).2.1 (z i).2.2)
      (fun i => price s (z i).1) := by
  let T := fun i => price s (z i).1
  let y := fun i => (z i).1.book (z i).2.1 (z i).2.2
  have h := (Strip.enough (fun i => (z i).1))
  have p : ∀ i, (z i).1.load ≤ T i := fun _ => flat ..
  have v : Budget T := fun i => (h i).trans (p i)
  have r : ∀ i, 0 < (y i).d := fun i => (Nat.zero_le _).trans_lt (Strip.loc_lt (a i))
  have b := ((Strip.paid_book z).mono p).seq
    ((paid_core P hs y r).mono (fun i => le_add_of_nonneg_left (zero_le_one.trans (h i))))
  have f := Fixed.var (F:=F) (X:=Strip.Request F)
  have u := Fixed.var (F:=F) (X:=Strip.Request F × ℕ)
  have k := f.fst.fst.snd.fst.bucket (u.fst.fst.fst.snd.snd.get u.snd) (.bit true) z v
    (fun i => le_trans (b:=((z i).1.size:ℝ)+1) ?_ ((z i).1.load_ge.trans (p i)))
  · exact (k.pair (f.fst.fst.fst.paid z v)).pair b
  · exact_mod_cast (by unfold Strip.size; omega : (z i).1.len ≤ (z i).1.size+1)


end NR15.Canvas
