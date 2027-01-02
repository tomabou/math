import NR15.Tier.SliceNorm
/-! On the selected columns the full exposed map and pullback
are already given by the local transfer. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Wire.Partial
open NR53 NR53.Phys NR53.Skew NR53.Wedge Classical Matrix Finset
open GridOp
variable {F : Type} [Field F] [DecidableEq F]
variable {r h n a b m : ℕ} {M : Rects F}
  {d : Fin b ↪ Fin h} {f : Fin m ↪ Fin n}
  {D U : Mem ℕ}


theorem row_formula (i j : Fin n) (l : i.val < r) (h : ℕ) (M : Rects F) :
    out (box r h n M) i.val j.val = M.2.2.2.2 i.val j.val -
      (block h n M.2.2.1).col i ⬝ᵥ (solved r h n M).col j +
      (solved r h n M).col i ⬝ᵥ ((block h n M.2.2.1).col j +
        block h h M.2.2.2.1 *ᵥ (solved r h n M).col j) := by
  have g (X Y : Grid F) :
      prod (r+h) h n (flip r h X) Y i.val j.val =
        (block h n X).col i ⬝ᵥ (block h n Y).col j := by
    rw [prod_at (l.trans_le (Nat.le_add_right r h))]
    exact sum_congr rfl fun k _ =>
      congrArg (· * Y k.val j.val) (rectangle_in _ l k.isLt)
  have y : (block h n (mixed (box r h n M))).col j =
      (block h n M.2.2.1).col j + block h h M.2.2.2.1 *ᵥ (solved r h n M).col j := by
    funext k
    change sum h n M.2.2.1 (prod (r+h) h n M.2.2.2.1 _) k.val j.val = _
    rw [sum,rectangle_in _ k.isLt j.isLt,prod_at (k.isLt.trans_le (Nat.le_add_left h r))]
    rfl
  rw [GridOp.out,GridOp.joint,rectangle_in _ l j.isLt,← y]
  exact congrArg₂ (· + ·) (congrArg (_ - ·) (g _ _)) (g _ _)

namespace Cover
variable (s : Cover M d f) (c : lists d D) (p : lists f U)
include s c p

theorem copy (a r : ℕ) (i : Fin b) (j : Fin m) :
    Q (box a b m (cut a b m D U M)) i.val j.val =
      Q (box r h n M) (d i).val (f j).val :=
  (embed_at d.injective ((solved a b m (cut a b m D U M)).col j) i).symm.trans
    (congrFun (s.solved_eq a r c p j).symm (d i))

theorem pull (i j : Fin m) (l : i.val < a) (v : (f i).val < r) :
    out (box a b m (cut a b m D U M)) i.val j.val =
      out (box r h n M) (f i).val (f j).val := by
  rw [row_formula i j l,row_formula (f i) (f j) v,s.solved_eq a r c p j,dot_embed,
    s.solved_eq a r c p i,dotProduct_comm (embed d _),dot_embed]
  have q (k : Fin m) : (block b m (cut a b m D U M).2.2.1).col k =
      (block h n M.2.2.1).col (f k) ∘ d := by
    rw [cut]
    exact congrArg (fun X => Matrix.col X k) (block_eq c p M.2.2.1)
  have w (z : Fin b → F) :
      block b b (cut a b m D U M).2.2.2.1 *ᵥ z =
        (block h h M.2.2.2.1 *ᵥ embed d z) ∘ d := by
    change block b b (crop b b D D M.2.2.2.1) *ᵥ z = _
    rw [block_eq c c]
    funext k
    exact (dot_embed d (block h h M.2.2.2.1 (d k)) z).symm
  have e : (cut a b m D U M).2.2.2.2 i.val j.val = M.2.2.2.2 (f i).val (f j).val := by
    change crop a m U U M.2.2.2.2 i.val j.val = _
    rw [crop,rectangle_in _ l j.isLt,p i,p j]
  rw [e,q,q,w,dotProduct_comm ((solved a b m _).col i)]
  rfl

end Cover
end NR15.Tier.Wire.Partial
