import NR15.Panel.Layer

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


theorem updated (z : s₀ j = false) (w₁ : j < m) (hl : skip a₁ j ≤ len a₁) :
    cell (combine a₁ m n s₀ Z₁ G₁ G₂ J) j i =
    (if j < n then cell a₁ j i else Z₁ j i) -
      ∑ k ∈ range J.1, G₁ (J.2 k) i * G₂ (J.2 k) j := by
  rw [cell,show len (combine a₁ m n s₀ Z₁ G₁ G₂ J) = len a₁+J.1 from rfl,sum_range_add]
  have a₂ := sum_congr (s₁:=range (len a₁)) rfl (fun k h =>
    old_term (n:=n) (J:=J) (i:=i) (Z₁:=Z₁) (G₁:=G₁) (G₂:=G₂) z w₁
      (show k < len a₁ from mem_range.mp h))
  have b₁ := sum_congr (s₁:=range J.1) rfl (fun k h =>
    latest (n:=n) (J:=J) (i:=i) (Z₁:=Z₁) (G₁:=G₁) (G₂:=G₂) z w₁ (mem_range.mp h) hl)
  rw [a₂,b₁,← sub_sub]
  have q : entry (combine a₁ m n s₀ Z₁ G₁ G₂ J) j i =
      if j < n then entry a₁ j i else Z₁ j i := by
    by_cases h : j < n
    · simp [entry,combine,tab_in _ _ w₁,z,h,h.not_ge]
    simp [entry,combine,tab_in _ _ w₁,z,h,le_of_not_gt h]
  rw [q]
  by_cases h : j < n <;> simp [h,cell]

theorem switched (z : s₀ j = true) (w₁ : j < m) :
    cell (combine a₁ m n s₀ Z₁ G₁ G₂ J) j i = Z₁ j i := by
  have h : entry (combine a₁ m n s₀ Z₁ G₁ G₂ J) j i = Z₁ j i := by
    simp [entry,combine,tab_in _ _ w₁,z]
  have a₂ : skip (combine a₁ m n s₀ Z₁ G₁ G₂ J) j =
      len (combine a₁ m n s₀ Z₁ G₁ G₂ J) := by
    simp [skip,combine,tab_in _ _ w₁,z,start,len]
  rw [cell,h,sum_eq_zero,sub_zero]
  intro k t₀
  simp [operand,tail,a₂,(mem_range.mp t₀).not_ge]

theorem listed_sum (g : Entries P J) (x : ℕ → F) :
    ∑ k ∈ range J.1, x (J.2 k) = ∑ k ∈ P, x k := by
  have y : (range J.1).image J.2 = P := by ext i;simp [g.mem i,mem_image]
  have u : Set.InjOn J.2 (range J.1) := by
    intro i a₁ k a₂ e
    rcases lt_trichotomy i k with l|l|l
    · exact ((g.order _ _ l (mem_range.mp a₂)).ne e).elim
    · exact l
    exact ((g.order _ _ l (mem_range.mp a₁)).ne e.symm).elim
  rw [← y,sum_image u]
end Panel
end NR15.Gate
