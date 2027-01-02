import NR15.Panel.Share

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


namespace Action
variable (v₁ : Moves b D c D' x y P E B Y)
include v₁

theorem localize (l : lo ≤ i) (r : j < hi)
    (h : Reached c D' i) (v : j ∈ cols c) (q : j ∉ E) :
    axis c D' j i = axis b D j i -
      ∑ k ∈ pane P lo hi, Y i k * axis b D j k := by
  rw [v₁.act_eq h v]
  unfold DP.act DP.read
  rw [v₁.switched.same _ (v₁.tr v) q _ (v₁.mem h.member)]
  rw [sum_congr (s₁:=P) rfl (show ∀ k ∈ P, Y i k * B j k = Y i k * axis b D j k from
    fun _ t => congrArg _ (v₁.switched.same _ (v₁.tr v) q _ (v₁.bestB.sub t)))]
  refine congrArg (axis b D j i - ·) (sum_subset (by intro k t₀;exact (mem_pane.mp t₀).1) ?_).symm
  intro k m u₁
  by_cases t₁ : k < lo
  · rw [v₁.forward h m (t₁.le.trans l),zero_mul]
  have p₀ : hi ≤ k := le_of_not_gt fun e => u₁ (mem_pane.mpr ⟨m,le_of_not_gt t₁,e⟩)
  have y₁ : axis b D j k = 0 := by_contra fun w₁ => (r.le.trans p₀).not_gt (axis_mem w₁).2
  rw [y₁,mul_zero]

theorem combines
    (a₀ : ∀ j, skip a₁ j ≤ len a₁)
    (old : ∀ j, member c lo hi j → j < n → ∀ i ∈ rows c, lo ≤ i → i < j →
      cell a₁ j i = axis b D j i)
    (g : Swapped c E s₀) (e : Entries (pane P lo hi) J)
    (i₁ : ∀ j ∈ cols c, j ∈ E → ∀ i ∈ rows c, Z₁ j i = axis c D' j i)
    (i₂ : ∀ j ∈ cols c, j ∉ E → n ≤ j → ∀ i ∈ rows c, Z₁ j i = axis b D j i)
    (y₁ : ∀ k ∈ P, ∀ i ∈ rows c, G₁ k i = Y i k)
    (y₂ : ∀ k ∈ P, ∀ j ∈ cols c, G₂ k j = axis b D j k) :
    Honest c D' lo hi (cell (combine a₁ (extent c) n s₀ Z₁ G₁ G₂ J)) := by
  intro j t₀ i r u₁ l
  have t₁ := t₀.1
  have h := (row.mp (Gate.sub _ t₁)).1
  by_cases s : j ∈ E
  · rw [switched ((g _ t₁).mpr s) h,i₁ j t₁ s i r.member]
  have z : s₀ j = false := Bool.eq_false_iff.mpr (mt (g _ t₁).mp s)
  rw [updated z h (a₀ _),listed_sum e (fun k => G₁ k i * G₂ k j),
    localize v₁ u₁ t₀.2.2 r t₁ s]
  refine congrArg₂ (· - ·) ?_ (sum_congr rfl ?_)
  · split
    · next v => exact old _ t₀ v _ r.member u₁ l
    next v => exact i₂ _ t₁ s (le_of_not_gt v) _ r.member
  intro k t
  have q₁ := (mem_pane.mp t).1
  rw [y₁ _ q₁ _ r.member,y₂ _ q₁ _ t₁]
end Action
end Panel
end NR15.Gate
