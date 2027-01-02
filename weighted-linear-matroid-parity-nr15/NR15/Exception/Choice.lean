import NR15.Exception.Restore

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Exception.Kernel

open NR53 NR15.Compact NR15.Scatter Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r M i j e : ℕ}
  {A B X Y V : Grid F} {p : Mem ℕ} {D : Directory}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {r₀ l₀ N₀ H₀ b₀ k₀ s₀ t₀ : ι → ℕ} {p₀ : ι → Mem ℕ}
  {A₀ X₀ Y₀ : ι → Grid F} {D₀ : ι → Directory}


def weight (r : ℕ) (A : Grid F) (t : ℕ) := count (live r (A t))

def major (b k r s : ℕ) (A : Grid F) (t : ℕ) : Bool :=
  decide (b < k ^ 8) || decide (4*(r+s)*k < 2000*k^3 * weight r A t)

def chosen (b k r s : ℕ) (A : Grid F) := build (tab false s (major b k r s A)) s

def cost (r : ℕ) (A : Grid F) (D : Directory) (t : ℕ) :=
  if mask D t then 0 else weight r A t

def solve (b k r l s : ℕ) (p : Mem ℕ) (A X : Grid F) :=
  corrected r l s p A X (chosen b k r s A)

theorem chosen_ok (A : Grid F) (b k r s : ℕ) : Runs (chosen b k r s A) s :=
  built _ _

theorem chosen_hit (h : t < s) (A : Grid F) (b k r : ℕ) :
    mask (chosen b k r s A) t ↔ b < k^8 ∨ 4*(r+s)*k < 2000*k^3 * weight r A t := by
  change tab false s (major b k r s A) t = true ↔ _
  simp [tab_in _ _ h,major]

theorem solve_value (pin : ∀ t < s, p t < r) (e : i < r) (h : j < l)
    (A X : Grid F) (b k : ℕ) :
    solve b k r l s p A X i j = state p A X s i j :=
  corrected_value pin (chosen_ok _ _ _ _ _) e h _ _

structure Bounds (N H b k r l s : ℕ) : Prop where
  pos : 0 < b
  marks : 0 < k
  limit : b ≤ H
  cap : H*H ≤ N
  cols : l ≤ N
  area : r*l ≤ 2*N*b
  room : r*(b*b) ≤ 2*N*b
  steps : s ≤ 6*b

def Few (k r s : ℕ) (A : Grid F) :=
  ∃ bad : Finset ℕ, bad.card ≤ 2000*k^3 ∧
    ∑ t ∈ range s \ bad, weight r A t ≤ 4*(r+s)*k

structure Thin (b k r s : ℕ) (A : Grid F) (D : Directory) : Prop where
  runs : Runs D s
  dense : k ^ 8 ≤ b → count D ≤ 4000*k^3
  sparse : ∑ t ∈ range s, cost r A D t ≤ 8*(r+s)*k


end NR15.Exception.Kernel
