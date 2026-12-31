import NR53.Formula
import Mathlib.Logic.Equiv.Fin.Basic

/-! The actual recursive block product, with the order of factors fixed.
A job contains the two dimensions and the two input array handles. -/
set_option autoImplicit false
namespace NR53

abbrev Job (F : Type) := (ℕ × ℕ) × Grid F × Grid F

def dot {F : Type} [Field F] (X Y : Grid F) (b i j : ℕ) :=
  ∑ k : Fin b, X i k.val * Y k.val j

namespace Formula
open Finset
variable {F : Type} [Field F] {q h R : ℕ} (f : Formula F q h R)

def zeroGrid (F : Type) [Field F] : Grid F := fun _ _ => 0

def scalar (x : Job F) : Grid F :=
  store (zeroGrid F) 0 (store (fun _ => 0) 0 (x.2.1 0 0 * x.2.2 0 0))

def child (t : Job F × ℕ) : Job F :=
  let n := t.1.1.1 / q
  let b := t.1.1.2 / h
  ((n,b),
    rectangle n b (fun i j =>
      linear (coeff f.left t.2) (fun u => t.1.2.1 (i + n*u.1.val) (j + b*u.2.val))),
    rectangle b n (fun i j =>
      linear (coeff f.right t.2) (fun u => t.1.2.2 (i + b*u.1.val) (j + n*u.2.val))))

def accumulate (t : ((Job F × ℕ) × Grid F) × Grid F) : Grid F :=
  let N := t.1.1.1.1.1
  let n := N / q
  rectangle N N (fun i j => t.1.2 i j +
    t.2 (i%n) (j%n) * f.output t.1.1.2 (i/n) (j/n))

def program : Recipe (Job F) (Grid F) :=
  ⟨R,zeroGrid F,scalar,f.child,f.accumulate⟩

def valid (q h d : ℕ) (x : Job F) : Prop := x.1.1 = q^d ∧ x.1.2 = h^d

omit [Field F] in
theorem sizes {d : ℕ} {x : Job F} (hq : 0 < q) (hh : 0 < h) (hx : valid q h (d+1) x) :
    x.1.1 / q = q^d ∧ x.1.2 / h = h^d := by
  rw [hx.1,hx.2,pow_succ,pow_succ h,Nat.mul_div_cancel _ hq,Nat.mul_div_cancel _ hh]
  exact ⟨rfl,rfl⟩

theorem valid_child (hq : 0 < q) (hh : 0 < h) (d : ℕ) (x : Job F)
    (hx : valid q h (d+1) x) (l : ℕ) : valid q h d (f.child (x,l)) :=
  sizes hq hh hx

theorem accumulation (d : ℕ) (x : Job F) (i j : ℕ) (hi : i < x.1.1)
    (hj : j < x.1.1) :
    let n := x.1.1 / q
    f.program.eval (d+1) x i j =
      ∑ l : Fin R, f.program.eval d (f.child (x,l.val)) (i%n) (j%n) *
        f.output l.val (i/n) (j/n) := by
  let n := x.1.1 / q
  let step := fun l acc => f.accumulate (((x,l),acc),f.program.eval d (f.child (x,l)))
  have eq (m : ℕ) : scan (zeroGrid F) step m i j =
      ∑ l : Fin m, f.program.eval d (f.child (x,l.val)) (i%n) (j%n) *
        f.output l.val (i/n) (j/n) := by
    induction m with
    | zero => simp [scan,zeroGrid]
    | succ m ih =>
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

theorem combine_blocks (x : Job F) (n b : ℕ)
    (en : x.1.1 / q = n) (eb : x.1.2 / h = b)
    (i j : ℕ) (hi : i < n) (hj : j < n) (z : Pos q q) :
    (∑ l : Fin R, dot (f.child (x,l.val)).2.1 (f.child (x,l.val)).2.2 b i j *
        f.out l z) =
    dot x.2.1 x.2.2 (h*b) (i+n*z.1.val) (j+n*z.2.val) := by
  rw [dot_split _ _ b]
  simp only [dot,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  let X := fun u : Pos q h => x.2.1 (i+n*u.1.val) (k.val+b*u.2.val)
  let Y := fun u : Pos h q => x.2.2 (k.val+b*u.1.val) (j+n*u.2.val)
  have eq := f.contraction X Y z
  refine Eq.trans (sum_congr rfl ?_) eq
  intro l _
  simp only [child,en,eb,rectangle_in _ hi k.isLt,rectangle_in _ k.isLt hj,
    coeff_fin,X,Y]

/-- The same recursive value used by the cost compiler computes every
entry of the rectangular product. No product is issued at unit cost. -/
theorem correct (hq : 0 < q) (hh : 0 < h) (d : ℕ) (x : Job F) (hx : valid q h d x)
    (i j : ℕ) (hi : i < q^d) (hj : j < q^d) :
    f.program.eval d x i j = dot x.2.1 x.2.2 (h^d) i j := by
  induction d generalizing x i j with
  | zero =>
    have ei : i = 0 := by simpa using hi
    have ej : j = 0 := by simpa using hj
    subst i j
    rw [dot,pow_zero,Fin.sum_univ_one]
    rfl
  | succ d ih =>
    obtain ⟨en,eb⟩ := sizes hq hh hx
    have hn : 0 < q^d := pow_pos hq _
    have hi' := Nat.mod_lt i hn
    have hj' := Nat.mod_lt j hn
    have ii : i / q^d < q := (Nat.div_lt_iff_lt_mul hn).mpr (by rwa [← pow_succ'])
    have jj : j / q^d < q := (Nat.div_lt_iff_lt_mul hn).mpr (by rwa [← pow_succ'])
    rw [f.accumulation d x i j (by rwa [hx.1]) (by rwa [hx.1]),en,pow_succ' h]
    let z : Pos q q := (⟨i / q^d,ii⟩,⟨j / q^d,jj⟩)
    have eq := f.combine_blocks x (q^d) (h^d) en eb (i%q^d) (j%q^d) hi' hj' z
    dsimp only [z] at eq
    rw [Nat.mod_add_div,Nat.mod_add_div] at eq
    refine Eq.trans (sum_congr rfl ?_) eq
    intro l _
    rw [ih _ (f.valid_child hq hh d x hx _) _ _ hi' hj']
    exact congrArg (fun a => _ * a) (f.output_fin l z.1 z.2)

end Formula
end NR53
