import NR15.Matrix.Formula
import NR53.Product
import Mathlib.Logic.Equiv.Fin.Basic

/-! The actual recursive block product, with the order of factors fixed.
A job contains three dimensions and the two input array handles. -/
set_option autoImplicit false
namespace NR15.Rect

open NR53

abbrev Packet (F : Type) := (ℕ × ℕ × ℕ) × Grid F × Grid F

namespace TensorRule
open Finset
variable {F : Type} [Field F] {q h w R : ℕ} (f : TensorRule F q h w R)

def zeroGrid (F : Type) [Field F] : Grid F := fun _ _ => 0

def scalar (x : Packet F) : Grid F :=
  store (zeroGrid F) 0 (store (fun _ => 0) 0 (x.2.1 0 0 * x.2.2 0 0))

def child (t : Packet F × ℕ) : Packet F :=
  let n := t.1.1.1 / q
  let b := t.1.1.2.1 / h
  let m := t.1.1.2.2 / w
  ((n,b,m),
    rectangle n b (fun i j =>
      linear (coeff f.left t.2) (fun u => t.1.2.1 (i + n*u.1.val) (j + b*u.2.val))),
    rectangle b m (fun i j =>
      linear (coeff f.right t.2) (fun u => t.1.2.2 (i + b*u.1.val) (j + m*u.2.val))))

def accumulate (t : ((Packet F × ℕ) × Grid F) × Grid F) : Grid F :=
  let N := t.1.1.1.1.1
  let n := N / q
  let M := t.1.1.1.1.2.2
  let m := M / w
  rectangle N M (fun i j => t.1.2 i j +
    t.2 (i%n) (j%m) * f.output t.1.1.2 (i/n) (j/m))

def program : Recipe (Packet F) (Grid F) :=
  ⟨R,zeroGrid F,scalar,f.child,f.accumulate⟩

def valid (q h w d : ℕ) (x : Packet F) : Prop := x.1.1 = q^d ∧ x.1.2.1 = h^d ∧ x.1.2.2 = w^d

omit [Field F] in
theorem sizes {d : ℕ} {x : Packet F} (hq : 0 < q) (hh : 0 < h) (hw : 0 < w) (hx : valid q h w (d+1) x) :
    x.1.1 / q = q^d ∧ x.1.2.1 / h = h^d ∧ x.1.2.2 / w = w^d := by
  rw [hx.1,hx.2.1,hx.2.2,pow_succ,pow_succ h,pow_succ w,Nat.mul_div_cancel _ hq,Nat.mul_div_cancel _ hh,Nat.mul_div_cancel _ hw]
  exact ⟨rfl,rfl,rfl⟩

theorem valid_child (hq : 0 < q) (hh : 0 < h) (hw : 0 < w) (d : ℕ) (x : Packet F)
    (hx : valid q h w (d+1) x) (l : ℕ) : valid q h w d (f.child (x,l)) :=
  sizes hq hh hw hx

theorem accumulation (d : ℕ) (x : Packet F) (i j : ℕ) (hi : i < x.1.1)
    (hj : j < x.1.2.2) :
    let n := x.1.1 / q
    let m := x.1.2.2 / w
    f.program.eval (d+1) x i j =
      ∑ l : Fin R, f.program.eval d (f.child (x,l.val)) (i%n) (j%m) *
        f.output l.val (i/n) (j/m) := by
  let n := x.1.1 / q
  let m := x.1.2.2 / w
  let step := fun l acc => f.accumulate (((x,l),acc),f.program.eval d (f.child (x,l)))
  have eq (a : ℕ) : scan (zeroGrid F) step a i j =
      ∑ l : Fin a, f.program.eval d (f.child (x,l.val)) (i%n) (j%m) *
        f.output l.val (i/n) (j/m) := by
    induction a with
    | zero => simp [scan,zeroGrid]
    | succ a ih =>
      rw [scan,Fin.sum_univ_castSucc]
      change f.accumulate _ i j = _
      rw [accumulate,rectangle_in _ hi hj]
      exact congrArg₂ (· + ·) ih rfl
  exact eq R

theorem dot_split (X Y : Grid F) (b i j : ℕ) :
    dot X Y (h*b) i j = ∑ k : Fin b, ∑ t : Fin h,
      X i (k.val + b*t.val) * Y (k.val + b*t.val) j := by
  unfold dot
  rw [← (finProdFinEquiv (m := h) (n := b)).sum_comp (fun t => X i t.val * Y t.val j),
    Fintype.sum_prod_type,sum_comm]
  rfl

theorem combine_blocks (x : Packet F) (n b m : ℕ)
    (en : x.1.1 / q = n) (eb : x.1.2.1 / h = b) (em : x.1.2.2 / w = m)
    (i j : ℕ) (hi : i < n) (hj : j < m) (z : Pos q w) :
    (∑ l : Fin R, dot (f.child (x,l.val)).2.1 (f.child (x,l.val)).2.2 b i j *
        f.out l z) =
    dot x.2.1 x.2.2 (h*b) (i+n*z.1.val) (j+m*z.2.val) := by
  rw [dot_split _ _ b]
  simp only [dot,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  let X := fun u : Pos q h => x.2.1 (i+n*u.1.val) (k.val+b*u.2.val)
  let Y := fun u : Pos h w => x.2.2 (k.val+b*u.1.val) (j+m*u.2.val)
  have eq := f.contraction X Y z
  refine Eq.trans (sum_congr rfl ?_) eq
  intro l _
  simp only [child,en,eb,em,rectangle_in _ hi k.isLt,rectangle_in _ k.isLt hj,
    coeff_fin,X,Y]

/-- The same recursive value used by the cost compiler computes every
entry of the rectangular product. No product is issued at unit cost. -/
theorem correct (hq : 0 < q) (hh : 0 < h) (hw : 0 < w) (d : ℕ) (x : Packet F) (hx : valid q h w d x)
    (i j : ℕ) (hi : i < q^d) (hj : j < w^d) :
    f.program.eval d x i j = dot x.2.1 x.2.2 (h^d) i j := by
  induction d generalizing x i j with
  | zero =>
    have ei : i = 0 := by simpa using hi
    have ej : j = 0 := by simpa using hj
    subst i j
    rw [dot,pow_zero,Fin.sum_univ_one]
    rfl
  | succ d ih =>
    obtain ⟨en,eb,em⟩ := sizes hq hh hw hx
    have hn : 0 < q^d := pow_pos hq _
    have hi' := Nat.mod_lt i hn
    have hm : 0 < w^d := pow_pos hw _
    have hj' := Nat.mod_lt j hm
    have ii : i / q^d < q := (Nat.div_lt_iff_lt_mul hn).mpr (by rwa [← pow_succ'])
    have jj : j / w^d < w := (Nat.div_lt_iff_lt_mul hm).mpr (by rwa [← pow_succ'])
    rw [f.accumulation d x i j (by rwa [hx.1]) (by rwa [hx.2.2]),en,em,pow_succ' h]
    let z : Pos q w := (⟨i / q^d,ii⟩,⟨j / w^d,jj⟩)
    have eq := f.combine_blocks x (q^d) (h^d) (w^d) en eb em (i%q^d) (j%w^d) hi' hj' z
    dsimp only [z] at eq
    rw [Nat.mod_add_div,Nat.mod_add_div] at eq
    refine Eq.trans (sum_congr rfl ?_) eq
    intro l _
    rw [ih _ (f.valid_child hq hh hw d x hx _) _ _ hi' hj']
    exact congrArg (fun a => _ * a) (f.output_fin l z.1 z.2)

end TensorRule
end NR15.Rect
