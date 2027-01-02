import NR15.Root.MileageMiddle

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Mileage
open NR53 Real Finset NR15.Root.Vault
open NR15.Root.Board.Phase
variable {R N G m q W a b t k i j w y d u r : ℕ} {ε z p : ℝ}

variable {s : Scale N R G ε} {f : Bool} {l H U c m' q' W' : ℕ}

variable {o H' : ℕ}

def temp (R G q m u : ℕ) := if G^5 < R then u else q + m

def buildFee (R G o m q u : ℕ) (ε : ℝ) :=
  menu ε m q (2*o+1) + if G^5 < R then menu ε u 0 (2*o+1) else 0

def resetFee (R G o b t k : ℕ) (ε : ℝ) :=
  if replace R G k then toll ε o R G b k t (early R G) else 0

def costs (R G o m q u b t : ℕ) (ε : ℝ) :=
  buildFee R G o m q u ε + resetFee R G o b t (temp R G q m u) ε

def count (R G m d : ℕ) := if G^8 < R then 0 else if G^5 < R then d else m
def credit (R G q H : ℕ) := count R G q H
def use (R G d : ℕ) := √(R:ℝ)*G*d

theorem use_nonneg (R G d : ℕ) : 0 ≤ use R G d := by unfold use; positivity
theorem use_add (R G m n : ℕ) : use R G (m+n) = use R G m + use R G n := by
  simp [use,mul_add]
@[simp] theorem use_zero (R G : ℕ) : use R G 0 = 0 := by simp [use]
theorem use_mono (R G : ℕ) (h : m ≤ q) : use R G m ≤ use R G q :=
  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by positivity)
theorem load_mono (R G : ℕ) (h : m ≤ q) : load R G m ≤ load R G q :=
  add_le_add_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by positivity)) _

structure Sizes (N R G o m q u b t : ℕ) : Prop where
  room : 2*o+1 ≤ N
  dark : b+1 ≤ R
  all : t ≤ 2*o
  now : 0 < m
  compact : 0 < u
  fit : m ≤ R
  cap : u ≤ R
  width : viable R G q

structure Charge (R G W m q u d H : ℕ) : Prop where
  light : G^8 < R → q ≤ u ∧ m ≤ u ∧ u ≤ W
  mid : R ≤ G^8 → G^5 < R →
    (m:ℝ) ≤ 2*√(R:ℝ)+2*d ∧ (u:ℝ) ≤ 2*√(R:ℝ)+2*d ∧
    (u:ℝ) ≤ √(R:ℝ)/2+2*(H+d:ℝ)

structure Post (R G q m u H d q' H' : ℕ) : Prop where
  width : q' = if replace R G (temp R G q m u) then 0 else temp R G q m u
  lower : H' ≤ H+d
  reset : changeBase R G (temp R G q m u) = true → H' = 0

end NR15.Root.Mileage
