import NR53.Selector
import NR53.Update

/-! Arithmetic on square tables inside a wide product budget.
The inverse of a singular table is only used with its success flag. -/
set_option autoImplicit false
namespace NR53
open Matrix Elim
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
  {s : ℝ} {a : I → X} {n t : I → ℕ} {A B : I → Grid F}

def mm (n : ℕ) (A B : Grid F) := wide ((n,n),A,B) n
def tr (n : ℕ) (A : Grid F) := rectangle n n (fun i j => A j i)

omit [DecidableEq F] in
@[simp] theorem block_mm (n : ℕ) (A B : Grid F) :
    block n n (mm n A B) = block n n A * block n n B := block_wide n n n A B

omit [DecidableEq F] in
@[simp] theorem block_tr (n : ℕ) (A : Grid F) :
    block n n (tr n A) = (block n n A)ᵀ := by
  unfold tr
  rw [block_rect]
  rfl

structure Dense (F : Type) [Field F] [DecidableEq F] (s : ℝ) (n t : I → ℕ) : Prop where
  prod : ProductSpec F s (fun n b => b ≤ n)
  gt : 2 < s
  pos : ∀ i, 0 < n i
  box : ∀ i, n i ≤ t i

noncomputable def bill (s : ℝ) (n t : I → ℕ) := fun i => wideTime s (n i) (t i)

namespace Dense
variable (h : Dense F s n t)
include h

theorem budget : Budget (bill s n t) := wide_budget h.pos h.box h.gt.le

theorem square (i : I) : (n i:ℝ) ≤ bill s n t i ∧ (n i:ℝ) ≤ bill s n t i ∧
    (n i:ℝ)*n i ≤ bill s n t i :=
  wide_small (h.pos i) (h.box i) h.gt.le

theorem cost (i : I) : wideTime s (n i) (n i) ≤ bill s n t i :=
  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h.box i)) (by positivity)

theorem small (i : I) : (n i:ℝ)^s ≤ bill s n t i := by
  have e : (n i:ℝ) ≠ 0 := by exact_mod_cast (h.pos i).ne'
  simpa only [wideTime,← Real.rpow_add_one e,sub_add_cancel] using h.cost i

theorem product (size : Paid F a n (bill s n t))
    (left : Paid F a A (bill s n t)) (right : Paid F a B (bill s n t)) :
    Paid F a (fun i => mm (n i) (A i) (B i)) (bill s n t) := by
  let x := fun i => ((n i,n i),A i,B i)
  exact (((size.pair size).pair (left.pair right)).pair size).seq
    ((h.prod.wide h.gt.le x n h.pos (fun _ => le_rfl)
      (fun _ => le_rfl) (fun _ => le_rfl)).mono h.cost)

theorem turn (size : Paid F a n (bill s n t)) (mat : Paid F a A (bill s n t)) :
    Paid F a (fun i => tr (n i) (A i)) (bill s n t) := by
  have q := Fixed.var (F := F) (X := ℕ × Grid F)
  have v := Fixed.var (F := F) (X := ((ℕ × Grid F) × ℕ) × ℕ)
  exact (size.pair mat).seq (q.fst.payRect q.fst
    ((v.fst.fst.snd.get v.snd).get v.fst.snd) _ h.budget h.square)

theorem factor (size : Paid F a n (bill s n t)) (mat : Paid F a A (bill s n t)) :
    Paid F a (fun i => rowOps (n i) (n i) (A i)) (bill s n t) := by
  apply ((size.pair size).pair mat).seq
  apply (paid_ops h.prod h.gt n n A h.pos).grow 2
  intro i
  have l := h.cost i
  unfold wideTime at l ⊢
  push_cast
  linarith

theorem invert (size : Paid F a n (bill s n t)) (mat : Paid F a A (bill s n t)) :
    Paid F a (fun i => Elim.invert (n i) (A i)) (bill s n t) :=
  (size.pair mat).seq ((paid_invert h.prod h.gt n A h.pos).mono h.small)

end Dense
end NR53
