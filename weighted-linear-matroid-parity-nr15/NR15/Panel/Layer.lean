import NR15.Panel.Page

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}
variable {b c : Board} {t : Tape} {m₀ : Mem Bool} {β : Bool}
open Run
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line
variable {u : Spec} {d : Split} {a : Tags} {p : Design u b D t d a} {sens : Sensor F X}
  {x₀ : X} {δ τ : ℝ} {w₀ : ℕ}
variable {v : Mem (Vector F)} {l : Schedule} {rt : Reply F}
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (rows b) (cols b) (axis b D)}
  {opt : Option Test}
variable {mask : Mem Bool} {a' : Tags} {r₀ : Response}
open Alight
variable {w w' : Mem ℕ} {S H : Finset ℕ} {q₀ : Alight.Result} {f₀ : Fees} {θ : ℝ}

variable {b₀ : Board} {u₀ : ℕ} {v₀ : Verdict} {s₀ : Mem Bool}
namespace Panel
variable {a₁ a₂ : Page F} {J : ListId} {G₁ G₂ Z₁ : Grid F}


def zeroRow (F : Type) [Field F] : Mem F := fun _ => 0
def after (a : Page F) (J : ListId) (G : Grid F) (f : Grid F) :=
  tab (zeroRow F) (len a+J.1) fun i => if i < len a then G i else f (J.2 (i-len a))

def start (a : Page F) (J : ListId) (n : ℕ) (s : Mem Bool) (i : ℕ) :=
  if s i then len a+J.1 else if i < n then skip a i else len a
def combine (a : Page F) (m n : ℕ) (s : Mem Bool) (Z G H : Grid F) (J : ListId) : Page F :=
  ((len a + J.1,tab 0 m (start a J n s)),
    tab (zeroRow F) m (fun i => if s i || decide (n ≤ i) then Z i else a.2.1 i),
    after a J a.2.2.1 G,after a J a.2.2.2 H)

theorem after_prev (a : Page F) (y : k < len a) (J : ListId) (G H : Grid F) :
    after a J G H k = G k := by
  rw [after,tab_in _ _ (lt_of_lt_of_le y (Nat.le_add_right _ J.1)),ite_eq_left y]

theorem after_next (a : Page F) (J : ListId) (y : k < J.1) (G H : Grid F) :
    after a J G H (len a+k) = H (J.2 k) := by
  rw [after,tab_in _ _ (by omega),ite_eq_right (by omega),Nat.add_sub_cancel_left]

theorem old_term (z : s₀ j = false) (v : j < m) (g : k < len a₁) :
    operand (combine a₁ m n s₀ Z₁ G₁ G₂ J) j i k =
    if j < n then operand a₁ j i k else 0 := by
  simp only [operand,tail,skip,first,second,combine,after_prev _ g,tab_in _ _ v,start,z,
    Bool.false_eq_true,↓reduceIte]
  split
  · rfl
  next h => simp [h,g.not_ge]

theorem latest (z : s₀ j = false) (v : j < m) (g : k < J.1) (hl : skip a₁ j ≤ len a₁) :
    operand (combine a₁ m n s₀ Z₁ G₁ G₂ J) j i (len a₁+k) =
      G₁ (J.2 k) i * G₂ (J.2 k) j := by
  have x₁ : start a₁ J n s₀ j ≤ len a₁+k := by
    rw [start,ite_eq_right (by simp [z])];split <;> omega
  simp only [operand,tail,skip,first,second,combine,after_next _ _ g,tab_in _ _ v,ite_eq_left x₁]

theorem skip_bound (a : Page F) (J : ListId) (s : Mem Bool) (Z G H : Grid F)
    (g : ∀ j, skip a j ≤ len a) : ∀ j, skip (combine a m n s Z G H J) j ≤ len (combine a m n s Z G H J) := by
  intro j
  by_cases l : j < m
  · simp only [skip,combine,tab_in _ _ l,len,start]
    have u := g j
    simp only [skip,len] at u
    split_ifs <;> omega
  simp only [skip,combine,tab_out _ _ (le_of_not_gt l),Nat.zero_le]

end Panel
end NR15.Gate
