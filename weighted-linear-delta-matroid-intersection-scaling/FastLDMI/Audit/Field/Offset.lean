import FastLDMI.Audit.Field.Tag
import FastLDMI.Audit.Field.Address

/-! A branch on an index of a disjoint sum. The dependent projections
below retain the index types for the two subprograms. Their exact scalar
realizations are copy and subtraction, without an enumeration search. -/
namespace FastLDMI.Audit.FieldCheck.Offset
open LDMI

variable {I J : Type} (a : Axis I) (b : Axis J)

theorem left (i : I) : (a.sum b).address (.inl i) = a.address i := rfl

theorem right (j : J) : (a.sum b).address (.inr j) = a.size + b.address j := rfl

theorem start (i : I) : (a.sum b).address (.inl i) < a.size := by
  rw [left,← Axis.length_size]
  exact a.address_lt _

theorem endAt (j : J) : ¬ (a.sum b).address (.inr j) < a.size :=
  Nat.not_lt_of_ge (Nat.le_add_right _ _)

def first : (i : I ⊕ J) → (a.sum b).address i < a.size → I
  | .inl i,_ => i
  | .inr j,e => False.elim (endAt a b j e)

def second : (i : I ⊕ J) → ¬ (a.sum b).address i < a.size → J
  | .inl i,e => False.elim (e (start a b i))
  | .inr j,_ => j

theorem copy_word (i : I ⊕ J) (e : (a.sum b).address i < a.size) :
    a.address (first a b i e) = (a.sum b).address i := by
  cases i with
  | inl => rfl
  | inr j => exact False.elim (endAt a b j e)

theorem subtract (i : I ⊕ J) (e : ¬ (a.sum b).address i < a.size) :
    b.address (second a b i e) = (a.sum b).address i - a.size := by
  cases i with
  | inl j => exact False.elim (e (start a b j))
  | inr j =>
    rw [right,Nat.add_sub_cancel_left]
    rfl

end FastLDMI.Audit.FieldCheck.Offset
