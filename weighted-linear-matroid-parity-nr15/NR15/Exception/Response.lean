import NR15.Exception.Product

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


theorem cheap_step (e : i < r) (h : j < l) (A Y : Grid F) (D : Directory) (p : Mem ℕ) (t : ℕ) :
    cheapStep r l p A D t Y i j =
    if mask D t then Y i j else Y i j + A t i * Y (p t) j := by
  unfold cheapStep
  split
  · rfl
  rw [value (live r (A t)) _ _ _ (built _ _) e]
  by_cases a : mask (live r (A t)) i
  · rw [ite_eq_left a,tab_in _ _ h]
  rw [ite_eq_right a]
  rw [live_hit e,not_ne_iff] at a
  rw [a,zero_mul,add_zero]

omit [DecidableEq F] in
theorem rank_step (e : i < r) (A V B : Grid F) (D : Directory) (p : Mem ℕ) (t j : ℕ)
    (hit : mask D t → whereIs D t < count D) :
    dot (rankStep r p A D t V) B (count D) i j = dot V B (count D) i j +
      A t i * (if mask D t then B (whereIs D t) j else dot V B (count D) (p t) j) := by
  have g (a : ℕ) (c : a < count D) : rankStep r p A D t V i a = V i a + A t i *
     (if mask D t then unitRow F (whereIs D t) a else V (p t) a) :=
    rectangle_in _ e c
  let x := fun a => if mask D t then unitRow F (whereIs D t) a else V (p t) a
  rw [update_product (x:=x) g]
  by_cases m : mask D t
  · simp only [x,ite_eq_left m,row_product B _ _ (hit m)]
  simp only [x,ite_eq_right m,dot]


end NR15.Exception.Kernel
