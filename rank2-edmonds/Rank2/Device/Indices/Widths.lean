import Rank2.Online.Composite
import Rank2.Online.Subset
import Mathlib.Data.Nat.Size

/-!
Widths for the online address constructors. Products use mixed radix.
A subtype keeps its ambient span, even if it is empty. No implication
from an enumeration fee to a bound on the span is assumed.
-/
set_option autoImplicit false

namespace Rank2.Device.Indices
open Online Online.Address

theorem mul_size (a b : ℕ) : (a*b).size ≤ a.size+b.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul_of_le_of_lt
    (Nat.lt_size_self a).le (Nat.lt_size_self b) (by exact Nat.two_pow_pos _)

theorem add_size (a b : ℕ) : (a+b).size ≤ max a.size b.size + 1 := by
  have h₁ := Nat.size_le.mp (le_max_left a.size b.size)
  have h₂ := Nat.size_le.mp (le_max_right a.size b.size)
  rw [Nat.size_le, pow_succ]
  omega

theorem succ_size (a : ℕ) : (a+1).size ≤ a.size+1 := by
  rw [Nat.size_le,pow_succ]
  have := Nat.lt_size_self a
  omega

theorem pow_size (a n : ℕ) : (a^n).size ≤ n*a.size+1 := by
  induction n with
  | zero => simp [Nat.size_one]
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul]
    exact (mul_size _ _).trans (by omega)

theorem finite_sum_size (a b k : ℕ) (ha : a.size ≤ k) (hb : b.size ≤ k) :
    (a+b).size ≤ k+1 :=
  (add_size _ _).trans (Nat.add_le_add_right (max_le ha hb) _)

variable {I : Type} [a : Address I]

theorem key_size (i : I) : (key i).size ≤ (span I).size :=
  Nat.size_le_size (Address.lt i).le

theorem subtype_size (p : I → Prop) :
    (span (Subtype p)).size = (span I).size := rfl

theorem option_size (I : Type) [Address I] :
    (span (Option I)).size ≤ (span I).size+1 :=
  succ_size _

theorem sum_size (I J : Type) [Address I] [Address J] :
    (span (I ⊕ J)).size ≤ max (span I).size (span J).size+1 :=
  add_size _ _

theorem product_size (I J : Type) [Address I] [Address J] :
    (span (I × J)).size ≤ (span I).size+(span J).size :=
  (mul_size (span J) (span I)).trans (Nat.add_comm _ _).le

/-- The intermediate multiplication, before adding the minor coordinate. -/
theorem offset_size (i : I) (J : Type) [Address J] :
    (span J * key i).size ≤ (span (I × J)).size :=
  Nat.size_le_size (Nat.mul_le_mul_left (span J) (Address.lt i).le)

/-- An address expression with at most `n` leaves. Basic spans are bounded
by `b` bits. A subtype is free and an option can add one leaf. The expression
may refer to a larger ambient type, which must itself be accounted for. -/
inductive Shape (b : ℕ) : (T : Type) → Address T → ℕ → Prop where
  | atom {T : Type} [a : Address T] (h : (span T).size ≤ b) : Shape b T a 1
  | sub {T : Type} [a : Address T] {n} (p : T → Prop)
      (x : Shape b T a n) : Shape b (Subtype p) inferInstance n
  | opt {T : Type} [a : Address T] {n}
      (x : Shape b T a n) : Shape b (Option T) inferInstance (n+1)
  | sum {T U : Type} [a : Address T] [d : Address U] {n m}
      (x : Shape b T a n) (y : Shape b U d m) : Shape b (T ⊕ U) inferInstance (n+m)
  | prod {T U : Type} [a : Address T] [d : Address U] {n m}
      (x : Shape b T a n) (y : Shape b U d m) : Shape b (T × U) inferInstance (n+m)

theorem Shape.width {b n : ℕ} (h : Shape b I a n) (hb : 0 < b) :
    0 < n*b ∧ (span I).size ≤ n*b := by
  induction h with
  | atom h => simp only [Nat.one_mul]; exact ⟨hb,h⟩
  | sub p _ ih => exact ih
  | opt _ ih =>
    rw [Nat.add_mul,Nat.one_mul]
    exact ⟨by omega,(option_size _).trans (by omega)⟩
  | sum _ _ u v =>
    rw [Nat.add_mul]
    exact ⟨by omega,(sum_size _ _).trans (by omega)⟩
  | prod _ _ u v =>
    rw [Nat.add_mul]
    exact ⟨by omega,(product_size _ _).trans (Nat.add_le_add u.2 v.2)⟩

theorem Shape.key {b n : ℕ} (h : Shape b I a n) (hb : 0 < b)
    (i : I) : (Address.key i).size ≤ n*b :=
  (key_size i).trans (h.width hb).2

/-- Spans with no holes. The equality is not required of subtypes. -/
def Dense (T : Type) [Address T] [Fintype T] : Prop := span T = Fintype.card T

namespace Dense

theorem fin (n : ℕ) : Dense (Fin n) := (Fintype.card_fin n).symm

theorem unit : Dense Unit := Fintype.card_unit.symm

theorem bool : Dense Bool := Fintype.card_bool.symm

variable {J : Type} [Address J] [Fintype I] [Fintype J]

theorem opt (h : Dense I) : Dense (Option I) := by
  change span I + 1 = _
  rw [h,Fintype.card_option]

theorem add (h : Dense I) (g : Dense J) : Dense (I ⊕ J) := by
  change span I + span J = _
  rw [h,g,Fintype.card_sum]

theorem mul (h : Dense I) (g : Dense J) : Dense (I × J) := by
  change span J * span I = _
  rw [h,g,Fintype.card_prod,Nat.mul_comm]

end Dense
end Rank2.Device.Indices
