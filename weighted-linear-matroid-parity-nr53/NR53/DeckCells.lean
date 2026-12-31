import NR53.DeckDirectory
import NR53.PoolTable

/-! A scalar slot is a private edge, oriented from the pin towards the variable. The other entries are direct physical contacts. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Substitute
variable {F : Type} [Field F]
namespace Deck
variable {x : Deck} {b : Bool} {i k j u : ℕ}
open Pool Skew Wedge Wedge.Recover
variable {Z : Type} [AddCommGroup Z] [Module F Z]
    {B : Form F Z} {D : Grid F} {μ τ : Mem Z}

def scalar (l : Pool F) (i : ℕ) := decide (i < l.n) && l.active i
def touch (x : Deck) (i j : ℕ) := x.bypass i && decide (x.owner i = j)

def cell (x : Deck) (D : Grid F) (l r : Pool F) (i j : ℕ) :=
  if scalar l i then
    if scalar r j then 0 else if x.touch (l.pos i) (r.pos j) then -1 else 0
  else if scalar r j then
    if x.touch (r.pos j) (l.pos i) then 1 else 0
  else D (x.num (l.pos i)) (x.num (r.pos j))

def table (x : Deck) (D : Grid F) :=
  let l := x.pool true F
  let r := x.pool false F
  rectangle l.t r.t (x.cell D l r)

def axisAt (x : Deck) (b : Bool) (μ τ : Mem Z) (k : ℕ) :=
  if k < x.n b then
    if x.active b k then τ (x.atSlot b k) else μ (x.atSlot b k)
  else μ (x.pos b k)

def present (x : Deck) (i : ℕ) := x.used i = true ∨ x.flex i = true

theorem present_at (h : k < x.t b) : x.present (x.pos b k) := by
  by_cases a : k < x.n b
  · rw [head_pos a]; exact Or.inl (taken a).2.1
  exact Or.inr (fits_iff.mp (read_tail (le_of_not_gt a) h).2.2).2.1

structure Physical (x : Deck) (D : Grid F) (B : Form F Z) (μ τ : Mem Z) : Prop where
  zero : ∀ i < x.1, ∀ j < x.1, x.present i → x.present j → x.row i = x.row j → B.val (μ i) (μ j) = 0
  grid : ∀ i < x.1, ∀ j < x.1, x.present i → x.present j → x.row i = true → x.row j = false →
    D (x.num i) (x.num j) = B.val (μ i) (μ j)
  unit : ∀ i < x.1, x.used i = true → x.flex i = true →
    ∀ j < x.1, B.val (τ i) (μ j) = if x.touch i j then -1 else 0
  same : ∀ i < x.1, x.used i = true → x.flex i = true →
    ∀ j < x.1, x.row i = x.row j → x.touch i j ≠ true
  both : ∀ i < x.1, x.used i = true → x.flex i = true →
    ∀ j < x.1, x.used j = true → x.flex j = true → B.val (τ i) (τ j) = 0

theorem edge (_d : k < x.t b) (g : scalar (x.pool b F) k = true) :
    x.used (x.pos b k) = true ∧ x.flex (x.pos b k) = true := by
  have a : k < x.n b := of_decide_eq_true (Bool.and_eq_true_iff.mp g).1
  rw [head_pos a]
  exact ⟨(taken a).2.1,(allowed F a).symm.trans (Bool.and_eq_true_iff.mp g).2⟩

variable (F) in
omit [AddCommGroup Z] [Module F Z] in
theorem axis_eq (μ τ : Mem Z) (_d : k < x.t b) :
    x.axisAt b μ τ k = if scalar (x.pool b F) k then τ (x.pos b k) else μ (x.pos b k) := by
  have h : (x.pool b F).n = x.n b := rfl
  by_cases m : k < x.n b
  · simp [scalar,axisAt,h,m,allowed F m,head_pos m]
  simp [scalar,axisAt,h,m]

end Deck
end NR53.Recovery
