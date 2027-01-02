import NR15.Flag.SummitExpense

/-! Cost algebra for static batches. All constants and logarithmic
powers are uniform, including when either local dimension is zero. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Summit
open NR53 NR15.Run NR15.Root
open scoped Classical

structure Size where
  N : ℕ
  R : ℕ
  m : ℕ
  p : ℕ
  r : ℕ
  pos : 1 ≤ r
  wide : r ≤ p
  nbound : N ≤ p
  rbound : R ≤ r
  mbound : m ≤ p

namespace Size
abbrev Fun := Size → ℝ
def P (x : Size) := (x.p:ℝ)
def D (x : Size) := (x.r:ℝ)
def L (x : Size) := (logFactor (x.p+x.r):ℝ)
def S (x : Size) := D x ^ (1/2:ℝ)
def B (x : Size) := P x * D x
def A (x : Size) := B x * S x

theorem oneL (x : Size) : 1 ≤ L x := Nat.one_le_cast.mpr (logFactor_pos _)
theorem oneD (x : Size) : 1 ≤ D x := Nat.one_le_cast.mpr x.pos
theorem DP (x : Size) : D x ≤ P x := Nat.cast_le.mpr x.wide
theorem oneP (x : Size) : 1 ≤ P x := x.oneD.trans x.DP
theorem oneS (x : Size) : 1 ≤ S x := Real.one_le_rpow x.oneD (by norm_num)
theorem oneB (x : Size) : 1 ≤ B x := one_le_mul_of_one_le_of_one_le x.oneP x.oneD
theorem BA (x : Size) : B x ≤ A x := le_mul_of_one_le_right
  (zero_le_one.trans x.oneB) x.oneS
theorem PB (x : Size) : P x ≤ B x := le_mul_of_one_le_right
  (zero_le_one.trans x.oneP) x.oneD

def Bud (f y : Fun) :=
  ∃ C d : ℕ, ∀ x, 0 ≤ f x ∧ f x ≤ (C:ℝ)* (L x)^d * y x

variable {f g u v : Fun}
namespace Bud
theorem of_le (a : ∀ x, 0 ≤ f x) (b : ∀ x, f x ≤ u x) : Bud f u :=
  ⟨1,0,fun x => ⟨a x,by simpa using b x⟩⟩

theorem lift (h : Bud f u) (e : ∀ x, u x ≤ v x) : Bud f v := by
  obtain ⟨C,d,w⟩ := h
  exact ⟨C,d,fun x => ⟨(w x).1,(w x).2.trans (mul_le_mul_of_nonneg_left
    (e x) (mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans x.oneL) _)))⟩⟩

theorem adapt (h : Bud f u) (e : ∀ x, f x = g x) : Bud g u := funext e ▸ h

theorem times (h : Bud f u) (k : Bud g v) :
    Bud (fun x => f x * g x) (fun x => u x * v x) := by
  obtain ⟨C,d,a⟩ := h
  obtain ⟨E,e,b⟩ := k
  refine ⟨C*E,d+e,fun x => ⟨mul_nonneg (a x).1 (b x).1,?_⟩⟩
  refine (mul_le_mul (a x).2 (b x).2 (b x).1 ((a x).1.trans (a x).2)).trans_eq ?_
  rw [Nat.cast_mul,pow_add];ring

theorem withL (h : Bud f u) (k : Bud g (fun _ => 1)) :
    Bud (fun x => f x*g x) u := (h.times k).lift fun x => (mul_one _).le
theorem byL (h : Bud f (fun _ => 1)) (k : Bud g v) :
    Bud (fun x => f x*g x) v := (h.times k).lift fun x => (one_mul _).le

theorem plus (h : Bud f u) (k : Bud g u) :
    Bud (fun x => f x + g x) u := by
  obtain ⟨C,d,a⟩ := h
  obtain ⟨E,e,b⟩ := k
  refine ⟨C+E,d+e,fun x => ⟨add_nonneg (a x).1 (b x).1,?_⟩⟩
  rw [Nat.cast_add,add_mul,add_mul]
  apply add_le_add
  · refine (le_mul_of_one_le_right (a x).1 (one_le_pow₀ x.oneL (n:=e))).trans ?_
    refine (mul_le_mul_of_nonneg_right (a x).2 (pow_nonneg (zero_le_one.trans x.oneL) _)).trans_eq ?_
    rw [pow_add];ring
  refine (le_mul_of_one_le_right (b x).1 (one_le_pow₀ x.oneL (n:=d))).trans ?_
  refine (mul_le_mul_of_nonneg_right (b x).2 (pow_nonneg (zero_le_one.trans x.oneL) _)).trans_eq ?_
  rw [pow_add];ring

theorem maximum (h : Bud f u) (k : Bud g u) :
    Bud (fun x => max (f x) (g x)) u := by
  have a := h.plus k
  obtain ⟨C,d,b⟩ := a
  obtain ⟨_,_,e⟩ := h
  obtain ⟨_,_,w⟩ := k
  exact ⟨C,d,fun x => ⟨(e x).1.trans (le_max_left ..),
    (max_le (le_add_of_nonneg_right (w x).1) (le_add_of_nonneg_left (e x).1)).trans (b x).2⟩⟩
end Bud
end Size
end NR15.Flag.Ordered.Bottom.Pass.Summit
