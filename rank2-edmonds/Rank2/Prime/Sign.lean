import Rank2.Prime.Chord
import Rank2.Prime.BinaryTwo

/-! Two binary encodings in a field, as a digit and as a sign. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}

def digit (K : Type) [Field K] (x : ZMod 2) : K := if x = 1 then 1 else 0
def sign (K : Type) [Field K] (x : ZMod 2) : K := 1 - 2 * digit K x

@[simp] theorem digit_zero (K : Type) [Field K] : digit K 0 = 0 := by simp [digit]
@[simp] theorem digit_one (K : Type) [Field K] : digit K 1 = 1 := by simp [digit]
@[simp] theorem sign_zero (K : Type) [Field K] : sign K 0 = 1 := by simp [sign]
@[simp] theorem sign_one (K : Type) [Field K] : sign K 1 = -1 := by simp [sign];ring

theorem digit_pair {x y : ZMod 2} (h : x ≠ y) :
    digit K x + digit K y = 1 := by
  rcases zmod_cases x with rfl|rfl <;> rcases zmod_cases y with rfl|rfl <;> simp_all

theorem sign_add (K : Type) [Field K] (x y : ZMod 2) :
    sign K (x+y) = sign K x * sign K y := by
  rcases zmod_cases x with rfl|rfl <;> rcases zmod_cases y with rfl|rfl <;>
    simp [Naji.twice]

theorem sign_sub (K : Type) [Field K] (x y : ZMod 2) :
    sign K (x-y) = sign K x * sign K y := by rw [Naji.sub_bit,sign_add]

theorem sign_sq (K : Type) [Field K] (x : ZMod 2) : sign K x ^ 2 = 1 := by
  rw [pow_two,←sign_add,Naji.twice,sign_zero]

theorem sign_live (K : Type) [Field K] (x : ZMod 2) : sign K x ≠ 0 := by
  intro h
  have hh := sign_sq K x
  simp [h] at hh

theorem sign_unique (h : (2:K) ≠ 0) : Function.Injective (sign K) := by
  have hn : (1:K) ≠ -1 := by intro e; apply h; linear_combination e
  intro x y e
  rcases zmod_cases x with rfl|rfl <;> rcases zmod_cases y with rfl|rfl <;>
    simp_all [Ne.symm hn]

theorem sign_choose {a b : K} (h : a^2 = b^2) : ∃ x, a = b * sign K x := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e
  · exact ⟨0,by simp [e]⟩
  exact ⟨1,by simp [e]⟩

theorem digit_sub (h : (2:K) = 0) (x y : ZMod 2) :
    digit K (x-y) = digit K x - digit K y := by
  rcases zmod_cases x with rfl|rfl <;> rcases zmod_cases y with rfl|rfl <;>
    simp [negative h]

theorem digit_add (h : (2:K) = 0) (x y : ZMod 2) :
    digit K (x+y) = digit K x + digit K y := by
  rw [←Naji.sub_bit,digit_sub h,sub_eq_add_neg,negative h]

end Rank2.Prime
