import NR15.Tier.WireBlock
import NR15.Tier.Normalize

/-! Rectangular implementation of the elimination and pullback.
Only the leading black rows of the ordinary form are expanded. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Wire.GridOp
open NR53 NR53.Phys NR53.Skew NR53.Wedge Classical Matrix Finset
variable {F : Type} [Field F] [DecidableEq F]

abbrev Rects (F : Type) := Grid F × Grid F × Grid F × Grid F × Grid F
abbrev Packet (F : Type) := (ℕ × ℕ × ℕ) × Rects F

def prod (k h n : ℕ) (X Y : Grid F) := wide ((k,h),X,Y) (k+n)
def flip (r h : ℕ) (L : Grid F) := rectangle r h (fun i j => L j i)
def sum (h n : ℕ) (L G : Grid F) := rectangle h n (fun i j => L i j + G i j)
def joint (r n : ℕ) (Z X Y : Grid F) := rectangle r n (fun i j => Z i j - X i j + Y i j)

variable (p : Packet F)
abbrev r := p.1.1
abbrev h := p.1.2.1
abbrev n := p.1.2.2
abbrev k := r p + h p
abbrev G := p.2.1
abbrev N := p.2.2.1
abbrev L := p.2.2.2.1
abbrev H := p.2.2.2.2.1
abbrev Z₀ := p.2.2.2.2.2
def Q := (Normalize.run (h p) (n p) (G p) (N p)).2
def left := prod (k p) (h p) (n p) (flip (r p) (h p) (L p)) (Q p)
def mixed := sum (h p) (n p) (L p) (prod (k p) (h p) (n p) (H p) (Q p))
def last := prod (k p) (h p) (n p) (flip (r p) (h p) (Q p)) (mixed p)
def out := joint (r p) (n p) (Z₀ p) (left p) (last p)
def result := (Q p,out p)

section
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable {h n r : ℕ}
  {Z : FieldBook F (Fin n) E V} {d : Fin h ≃ E} {b : Rects F}
abbrev box (r h n : ℕ) (b : Rects F) : Packet F := ((r,h,n),b)

structure Printed (Z : FieldBook F (Fin n) E V) (d : Fin h ≃ E)
    (r : ℕ) (b : Rects F) : Prop where
  sys : block h h b.1 = system Z d
  data : block h n b.2.1 = right Z d
  mat : block h n b.2.2.1 = contact Z d
  top : block h h b.2.2.2.1 = core Z d
  first : ∀ i j : Fin n, i.val < r → b.2.2.2.2 i.val j.val = Z.mat (Z.names.first i) (Z.names.first j)

abbrev solved (r h n : ℕ) (b : Rects F) := block h n (Q (box r h n b))

theorem prod_at {k i : ℕ} (l : i < k) (j : Fin n) (X Y : Grid F) :
    prod k h n X Y i j.val = ∑ e : Fin h, X i e.val * Y e.val j.val :=
  rectangle_in _ l (j.isLt.trans_le (Nat.le_add_left n k))

variable (u : Printed Z d r b) (a : Simple Z)
include u

theorem Printed.mixed_eq :
    block h n (mixed (box r h n b)) = contact Z d + core Z d * solved r h n b := by
  rw [← u.mat,← u.top]
  ext i j
  change sum h n b.2.2.1 (prod (r+h) h n b.2.2.2.1 _) i.val j.val = _
  rw [sum,rectangle_in _ i.isLt j.isLt,prod_at (i.isLt.trans_le (Nat.le_add_left h r))]
  rfl

theorem product_at {X Y : Grid F} {i j : Fin n} (m : i.val < r) :
    prod (r+h) h n (flip r h X) Y i.val j.val =
      ((block h n X)ᵀ * block h n Y) i j := by
  rw [prod_at (m.trans_le (Nat.le_add_right r h)),Matrix.mul_apply]
  exact sum_congr rfl fun k _ =>
    congrArg (· * Y k.val j.val) (rectangle_in _ m k.isLt)

include a
theorem Printed.solution :
    Solution Z (canon Z d (solved r h n b)) := by
  apply Wire.solution
  have reg : Regular (block h h b.1) := u.sys.symm ▸ a.nonsingular d
  rw [← u.sys,← u.data]
  exact Normalize.solve h n _ _ reg

theorem Printed.output (i j : Fin n) (m : i.val < r) :
    out (box r h n b) i.val j.val = kernel Z (canon Z d (solved r h n b)) i j := by
  rw [out,joint,rectangle_in _ m j.isLt,kernel_row Z d _ a.alt]
  have y : left (box r h n b) i.val j.val =
      ((contact Z d)ᵀ * solved r h n b) i j := by
    rw [← u.mat]
    exact product_at u m
  have v : last (box r h n b) i.val j.val =
      ((solved r h n b)ᵀ * (contact Z d + core Z d * solved r h n b)) i j := by
    rw [← u.mixed_eq]
    exact product_at u m
  rw [y,v]
  exact congrArg (fun z => z - _ + _) (u.first i j m)

end
end NR15.Tier.Wire.GridOp
