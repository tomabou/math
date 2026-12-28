import GMP.Time.Search.MiniTraits

/-!
# The fixed scalar record carried by a local arrival
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

abbrev Ends := ℕ × ℕ
abbrev Words := ℕ × ℕ × ℕ × ℕ
abbrev Sample := (Ends × Ends × Ends) × Words × ℕ × ℕ

def interval (e : Sample) := e.1.1
def first (e : Sample) := e.1.2.1
def second (e : Sample) := e.1.2.2
def pointType (e : Sample) := e.2.1.1
def handled (e : Sample) := e.2.1.2.1
def required (e : Sample) := e.2.1.2.2.1
def inherited (e : Sample) := e.2.1.2.2.2
def key (e : Sample) := e.2.2.1
def level (e : Sample) := e.2.2.2

structure Allowed (k : ℕ) (e : Sample) : Prop where
  pos : 0 < k
  point : pointType e < 2^k
  handles : handled e < 2^k
  target : required e < 2^k
  old : inherited e < 2^k

def Label (f : Sample → ℕ) : Attribute Sample :=
  fun e i => (f e).testBit i = true

theorem sample_scalar : Scalar Bit Sample := by repeat' constructor

theorem short_word {i k v : ℕ} (h : v < 2^k) (e : v.testBit i = true) : i < k := by
  by_contra! le
  have lt := h.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) le)
  exact Bool.false_ne_true ((Nat.testBit_lt_two_pow lt).symm.trans e)

theorem low_row {k v : ℕ} (pos : 0 < k) (h : v < 2^k) :
    Represents k v (fun i j => i = 0 ∧ v.testBit j = true) := by
  have le : k ≤ width k := Nat.le_mul_of_pos_left _ pos
  refine ⟨h.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) le),?_⟩
  intro i _ j _
  by_cases z : i = 0
  · simp [denotes,cell,z]
  have b := Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero z)
  have lt : k ≤ cell k i j := b.trans (Nat.le_add_right _ _)
  have off := Nat.testBit_lt_two_pow (h.trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) lt))
  simp [denotes,off,z]

def label (f : Sample → ℕ) (view : View Bit f)
    (bound : ∀ {k e}, Allowed k e → f e < 2^k) : Tags Sample Allowed (Label f) where
  row z := ret (f z)
  check := .value .index view
  cost := 0
  price := fun _ => le_rfl
  size h _ u := short_word (bound h) u
  spec h := low_row h.pos (bound h)

def leftTags := label pointType (by unfold pointType; certify_cost) Allowed.point
def maskTags := label handled (by unfold handled; certify_cost) Allowed.handles
def targetTags := label required (by unfold required; certify_cost) Allowed.target
def ageTags := label inherited (by unfold inherited; certify_cost) Allowed.old

end GMP.Search.Mini

