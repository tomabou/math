import Rank2.Internal.NajiHomogeneous
/-! Binary interval coordinates for cyclic orders. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Naji
open scoped Classical
variable {a b c d x y z : ℕ}

abbrev Bit := ZMod 2

theorem binary (x : Bit) : x = 0 ∨ x = 1 := by
  revert x
  decide +kernel

theorem twice (x : Bit) : x+x=0 := by
  rcases binary x with rfl|rfl <;> decide

theorem neg_bit (x : Bit) : -x = x := neg_eq_iff_add_eq_zero.mpr (twice x)

theorem sub_bit (x y : Bit) : x - y = x + y := by rw [sub_eq_add_neg,neg_bit]

theorem bit_ne {x y : Bit} : x - y = 1 ↔ x ≠ y := by
  rcases binary x with rfl|rfl <;> rcases binary y with rfl|rfl <;> decide

def test (P : Prop) : Bit := if P then 1 else 0

@[simp] theorem test_one {P : Prop} : test P = 1 ↔ P := by simp [test]

@[simp] theorem test_zero {P : Prop} : test P = 0 ↔ ¬P := by simp [test]

@[simp] theorem test_eq {P Q : Prop} : test P = test Q ↔ (P ↔ Q) := by
  by_cases p : P <;> by_cases q : Q <;> simp [test,p,q]

theorem test_not (P : Prop) : test (¬P) = 1 + test P := by
  by_cases p : P <;> simp [test,p,twice]

def before (a b : ℕ) : Bit := test (a < b)
def span (a b c : ℕ) := before a c - before b c + before b a
def chord (a b x y : ℕ) := span a b x - span a b y

theorem before_rev (h : a ≠ b) : before a b = 1 - before b a := by
  rw [sub_bit, before, before, ← test_not]
  exact test_eq.mpr (by omega)

theorem span_rev (h : a ≠ b) : span a b c = 1 - span b a c := by
  unfold span
  rw [before_rev h]
  abel

theorem chord_eq (a b x y : ℕ) :
    chord a b x y = before a x - before b x - before a y + before b y := by
  unfold chord span
  abel

theorem chord_swap (a b x y : ℕ) : chord b a x y = chord a b x y := by
  rw [chord_eq,chord_eq,← neg_bit (before a x - before b x - before a y + before b y)]
  abel

theorem chord_rev (a b x y : ℕ) : chord a b y x = chord a b x y := by
  unfold chord
  rw [← neg_bit (span a b x - span a b y),neg_sub]

theorem chord_trans (a b c x y : ℕ) :
    chord a c x y = chord a b x y + chord b c x y := by
  rw [chord_eq,chord_eq,chord_eq]
  abel

theorem chord_right (a b x y z : ℕ) :
    chord a b x z = chord a b x y + chord a b y z := by
  unfold chord
  abel

theorem chord_switch (ax : a ≠ x) (ay : a ≠ y) (bx : b ≠ x) (by' : b ≠ y) :
    chord a b x y = chord x y a b := by
  rw [chord_eq,chord_eq,before_rev ax,before_rev ay,before_rev bx,before_rev by']
  rw [← neg_bit (before x a - before y a - before x b + before y b)]
  abel

def Inside (a b x : ℕ) :=
  (a < x ∧ x < b) ∨ (b < a ∧ (a < x ∨ x < b))

theorem span_eq (ab : a ≠ b) (xb : x ≠ b) :
    span a b x = test (Inside a b x) := by
  rcases lt_or_gt_of_ne ab with e|e
  · rcases lt_or_gt_of_ne xb with f|f
    · simp [span,before,Inside,test,f,not_lt.mpr e.le,not_lt.mpr f.le]
    · have h := e.trans f
      simp [span,before,Inside,test,f,h,not_lt.mpr e.le,not_lt.mpr f.le]
  · rcases lt_or_gt_of_ne xb with f|f
    · have h := f.trans e
      simp [span,before,Inside,test,e,f,not_lt.mpr h.le,not_lt.mpr f.le]
    · simp [span,before,Inside,test,e,f,not_lt.mpr f.le]

theorem span_linear (h : a < b) (xb : x ≠ b) : span a b x = test (a < x ∧ x < b) := by
  simp [span_eq h.ne xb,Inside,not_lt.mpr h.le]

theorem chord_separates (ab : a ≠ b) (xb : x ≠ b) (yb : y ≠ b) :
    chord a b x y = 1 ↔ ¬(Inside a b x ↔ Inside a b y) := by
  rw [chord,bit_ne,span_eq ab xb,span_eq ab yb,Ne,test_eq]

theorem chord_agree (ab : a ≠ b) (xb : x ≠ b) (yb : y ≠ b) :
    chord a b x y = 0 ↔ (Inside a b x ↔ Inside a b y) := by
  rw [chord,sub_eq_zero,span_eq ab xb,span_eq ab yb,test_eq]

theorem chord_ne (h : chord a b x y = 1) : a ≠ b ∧ x ≠ y := by
  constructor
  · rintro rfl
    simp [chord_eq,twice] at h
  · rintro rfl
    simp [chord] at h

theorem chord_order (h : a < b) (k : b < c) (l : c < d) : chord a c b d = 1 := by
  rw [chord,span_linear (h.trans k) k.ne,span_linear (h.trans k) l.ne']
  simp [h,k,not_lt.mpr l.le,test]

end Rank2.Internal.Naji
