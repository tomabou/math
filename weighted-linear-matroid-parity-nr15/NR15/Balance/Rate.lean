import NR15.Balance.Travel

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


namespace New

def stock (u : Spec) (b : Board) (n : ℕ) := worth (tall u) (short u) b (arrivals b n)

theorem scope_eq (b : Board) (n : ℕ) : scope b n (extent b) = arrivals b n := by
  ext i;rw [scope,mem_pane,arrivals,mem_filter]
  exact and_congr_right fun g => and_iff_left (in_sites g)

theorem mass_le (b : Board) (n : ℕ) (u : Spec) :
    mass (arrivals b n) b (billOf u) ≤ 2 * stock u b n := by
  let A := arrivals b n
  change A.card * (2*short u) + (dark A (ink b)).card*(2*tall u) ≤
    2*(A.card * (4*short u)+(dark A (ink b)).card*tall u)
  nlinarith [Nat.zero_le (A.card * short u)]

theorem amount_le (b : Board) (n : ℕ) (u : Spec) :
    WP.volume (places b n) (span u) ≤ stock u b n :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (show short u ≤ 4*short u by omega)) le_rfl

theorem Accurate.quantity (y : Accurate u b D) (r : Rates u D δ k τ) (n : ℕ) :
    total (billOf u) b D (left b) n (extent b) ≤ stock u b n := by
  rw [Alight.total,scope_eq,stock,← cost_of_set];apply sum_le_sum
  intro i h
  have m := sites_col (mem_filter.mp h).1
  have v₁ := value_le y.firm (y.workable r n).close.high m
  have t₁ := (count_bound b (left b i) (ink b i)).trans
    ((seq_count ..).le.trans (y.fit.count (ink b i)))
  have q : 0 < short u := r.frame.scale.trans_le r.frame.small
  change Alight.weight (short u) _ _ _ _ ≤ _
  change cutoff b (left b) i ≤ _ at t₁
  unfold Alight.weight face Sponsor.real Alight.length
  split <;> cases z : ink b i <;> rw [z] at t₁ <;> simp only [spanAt,
    Bool.false_eq_true,↓reduceIte] at t₁ ⊢ <;> omega

theorem Accurate.effort_le (y : Accurate u b D) (r : Rates u D δ k τ) (n : ℕ) :
    effort (billOf u) b (scope b n (extent b))
      (total (billOf u) b D (left b) n (extent b)) ≤ 8*(bulk u+stock u b n) := by
  have h₁ := y.quantity r n
  have h₂ := mass_le b n u
  have h₃ : tall u ≤ bulk u := Nat.le_mul_of_pos_right _ r.frame.col
  have h₄ : 0 < tall u := r.frame.wide
  rw [effort,scope_eq]
  rw [show 5*baseN (billOf u)*block (billOf u) = 5*bulk u from Nat.mul_assoc ..]
  change tall u + _ + _ + _ + _ ≤ _
  omega

end New

end NR15.Gate
