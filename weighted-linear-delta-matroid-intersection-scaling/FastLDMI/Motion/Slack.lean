import FastLDMI.Motion.Basis

/-!
# One integral unit of motion

The inequality is checked on a single nonzero contact in the new
coordinates. Two lowering directions require two units of slack.
The second unit follows from parity. No division in the field by two
is involved.
-/
open Matrix Finset Sum LDMI
open scoped Matrix
namespace FastLDMI.Motion
open Polar Port Star Scan
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {m : V → V} {B : Matrix V V K} {t : Finset V} {i j a : V}
  {q : V → ℤ} {c : ℤ} {d : Decision V K}

namespace Decision
variable (d)
def inside (B : Matrix V V K) : Matrix V V K := Matrix.of fun i j =>
  if d.group i = d.group j ∧ d.mode i = .full then B i j else 0

def outer (B : Matrix V V K) := d.transformed B - d.inside (d.transformed B)

omit [Fintype V] in
theorem filter (h : Respects (-q) q B) : Respects (-q) q (d.inside B) := by
  intro i j n
  apply h; intro e; exact n (by simp [inside,e])

omit [Fintype V] in
theorem alt (p : Alt B) (e : Shape m t d) : Alt (d.inside B) := by
  constructor
  · intro i; simp [inside,p.diag]
  intro i j
  by_cases y : d.group i = d.group j
  · simp [inside,y,e.same y,p.skew i j]; split <;> simp
  simp [inside,y,Ne.symm y]

theorem outer_alt (p : Alt B) (e : Shape m t d) : Alt (d.outer B) := by
  apply Star.alt_of_quad; intro x
  rw [outer,sub_mulVec,dotProduct_sub,Star.alternating (d.skew p),
    Star.alternating (d.alt (d.skew p) e),sub_zero]

theorem outside (p : d.outer B i j ≠ 0) :
    (d.group i ≠ d.group j ∨ d.mode i ≠ .full) ∧ d.transformed B i j ≠ 0 := by
  by_cases g : d.group i = d.group j ∧ d.mode i = .full
  · exact (p (by simp [outer,inside,g])).elim
  exact ⟨by tauto,by simpa [outer,inside,g] using p⟩

end Decision

namespace Shape
variable (p : Shape m t d)
include p

theorem inside_eq : d.transformed (d.inside B) = d.inside (d.transformed B) := by
  ext i j
  simp only [Decision.transformed,Decision.inside,of_apply,Matrix.mul_apply,transpose_apply]
  have cut (b : Prop) [Decidable b] (f : V → K) :
      (if b then ∑ i, f i else 0) = ∑ i, if b then f i else 0 := by split <;> simp [*]
  rw [cut]
  apply sum_congr rfl
  intro k _
  by_cases z : d.back k j = 0
  · simp [z]
  have y (b : Prop) [Decidable b] (v w : K) :
      (if b then v * w else 0) = (if b then v else 0) * w := by split <;> simp
  rw [y,cut]
  congr 1
  apply sum_congr rfl
  intro l _
  by_cases w : d.back l i = 0
  · simp [w]
  simp [p.scoped_col w,p.scoped_col z,p.same (p.scoped_col w),mul_ite]

theorem outer_eq : d.outer B = d.transformed (B - d.inside B) := by
  rw [Decision.outer,← p.inside_eq]
  simp only [Decision.transformed,Matrix.mul_sub,Matrix.sub_mul]

omit [Fintype V] [DecidableEq V] in
theorem apart (e : i ≠ j) (b : d.group i ≠ d.group j ∨ d.mode i ≠ .full)
    (x : d.down m i) (y : d.down m j ∨ d.mode j = .off) : d.group i ≠ d.group j := by
  intro a
  have f := b.resolve_left (not_not.mpr a)
  have k := p.same a
  have u := p.single a f
  rcases x with ⟨x,r⟩|⟨x,_⟩ <;> rcases y with (⟨y,s⟩|⟨y,_⟩)|y <;> grind

end Shape

theorem slack (e : Respects (-q) q B) (p : Alt B) (f : Shape m t d)
    (g : Grading q c d) (v : Clear m d (tight q B))
    (z : d.outer B i j ≠ 0) (x : d.step m i = -1) (y : d.step m j ≤ 0) :
    1 - d.step m j ≤ q i + q j := by
  have a := (d.step_neg m i).mp x
  have b : d.down m j ∨ d.mode j = .off := by
    rw [← d.step_neg m,← d.step_zero m]
    have := d.options m j; omega
  obtain ⟨r,u⟩ := d.outside z
  have diff := f.apart ((d.skew p).ne u) r a b
  have n := v diff.symm b a
  rw [← Decision.form,← g.leading e,tight_apply] at n
  have w : q i + q j ≠ 0 := by
    intro h
    rw [if_pos (by omega),(d.skew p).skew j i] at n
    exact u (neg_eq_zero.mp n)
  have h := g.transport e u
  rw [Pi.neg_apply] at h
  by_cases m' : d.step m j = 0
  · omega
  have pi := g.live (i := i) (fun k => by rw [(d.step_zero m _).mpr k] at x; omega)
  have pj := g.live (i := j) (fun k => m' ((d.step_zero m _).mpr k))
  have := d.options m j
  omega

theorem one_step (e : Respects (-q) q B) (p : Alt B) (f : Shape m t d)
    (g : Grading q c d) (v : Clear m d (tight q B)) :
    Respects (-(d.next m q 1)) (d.next m q 1) (d.outer B) := by
  intro i j z
  have h := g.transport e (d.outside z).2
  have b := d.options m i
  have c := d.options m j
  have k := slack e p f g v z
  have l := slack e p f g v (i := j) (j := i) (fun e => z ((d.outer_alt p f).rev e))
  simp only [Pi.neg_apply,Decision.next,one_mul] at h ⊢
  omega

end FastLDMI.Motion
