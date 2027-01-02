import NR15.Panel.Load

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


theorem cost_le (h : Moves b D c D' x y P E B Y) (z : Entries P J)
    (e : Swapped c E s₀) (f : extent b ≤ N) (g : extent c ≤ N) (f₀ : extent b₀ ≤ N) :
    cost (inputs b D J c D' s₀ Y b₀ v) ≤
      2*N + P.card * ((N+1)*(width D+width D'+4)) := by
  have l := (switch_list e).card.symm.le.trans (h.switched_count.trans
    (card_le_card inter_subset_left))
  simp only [cost,inputs,lifts,← z.card]
  have y₁ := Nat.mul_le_mul l (Nat.add_le_add_right (Nat.mul_le_mul_right (width D'+1) g) 1)
  have y₂ := Nat.mul_le_mul_left P.card (Nat.add_le_add_right g 1)
  have y₃ := Nat.mul_le_mul_left P.card (Nat.add_le_add_right (Nat.mul_le_mul_right (width D+1) f) 1)
  linarith only [y₁,y₂,y₃,f₀,g,Nat.zero_le (P.card*N),Nat.zero_le (P.card*width D),
    Nat.zero_le (P.card*width D'),Nat.zero_le P.card]

def sights (b : Board) (w : Mem ℕ) (lo hi : ℕ) :=
  (scope b lo hi).filter fun i => lo < w i

theorem sight : j ∈ sights b w lo hi ↔ j ∈ sites b ∧ lo ≤ j ∧ j < hi ∧ lo < w j := by
  simp only [sights,scope,mem_filter,mem_pane,and_assoc]

theorem includes (l : Firm b D) (e : upper b D w) (a : member b lo hi j)
    (q : lo < tip b D j) : chief b j ∈ sights b w lo hi := by
  have v₀ := a.1
  have g := (origin b).mem _ v₀
  have h := (l.copies g v₀ (chief_family v₀)).2
  rw [← h] at q
  have p₁ := (e _ g)
  exact sight.mpr ⟨chief_mem v₀,(q.trans_le (tip_le ..)).le,
    ((origin b).low _ v₀).trans_lt a.2.2,q.trans_le p₁.1⟩

def needed (_b : Board) (w : Mem ℕ) (lo hi : ℕ) (r : Mem Bool) (j : ℕ) :=
  r j && decide (lo ≤ j) && decide (j < hi) && decide (lo < w j)

def request (b : Board) (w : Mem ℕ) (lo hi : ℕ) : Gather.Request :=
  (extent b,tab false (extent b) (needed b w lo hi (Alight.chosen b)),
    tab false (extent b) (ink b))

theorem included : (request b w lo hi).2.1 j = true ↔ j ∈ sights b w lo hi := by
  by_cases h : j < extent b
  · simp [request,tab_in _ _ h,needed,chosen_iff,sight,and_assoc]
  rw [request];simp only [tab_out _ _ (le_of_not_gt h)]
  exact iff_of_false Bool.false_ne_true fun x => h (in_sites (sight.mp x).1)

theorem requests :
    Gather.rates (request b w lo hi) β ≤ (colored (ink b) (sights b w lo hi) β).card := by
  apply card_le_card
  intro j v
  obtain ⟨l,q,h⟩ := Gather.mem_indices.mp v
  change j < extent b at l
  simp only [request,tab_in _ _ l] at h
  exact mem_colored.mpr ⟨included.mp q,fun e => h.trans e⟩

end Panel
end NR15.Gate
