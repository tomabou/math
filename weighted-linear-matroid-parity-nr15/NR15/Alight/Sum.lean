import NR15.Alight.Periods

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
variable {w : Mem ℕ} {K : Mem ℕ} {sl : Span} {S H : Finset ℕ} {j₀ : ℕ}
  {h : ℕ}
namespace Alight
variable {f₀ : Fees} {v' : Raw F X} {rate : ℕ} {g L₀ : Mem ℕ}
  {α₀ : Buckets.Table F} {η : ℝ}
variable {req : Req F X} {out : Output F X} {t₀ : ℕ}
variable {y₀ : Works f₀ b D w δ k τ sens x₀}

def beforeCut (b : Board) (t : ℕ) := (sites b).filter fun i => i < t

theorem begin_next (z : lo ≤ hi) :
    beforeCut b lo ∪ scope b lo hi = beforeCut b hi ∧ Disjoint (beforeCut b lo) (scope b lo hi) := by
  constructor
  · ext i
    simp only [beforeCut,mem_union,mem_filter,scope,mem_pane]
    by_cases u : i < lo
    · simp [u,u.trans_le z,u.not_ge]
    simp [u,le_of_not_gt u]
  exact disjoint_left.mpr fun _ l g => ((mem_filter.mp l).2.not_ge (mem_pane.mp g).2.1)

theorem mass_next (z : lo ≤ hi) :
    mass (beforeCut b hi) b f₀ = mass (beforeCut b lo) b f₀ + mass (scope b lo hi) b f₀ := by
  have v := begin_next (b:=b) z
  rw [← v.1,mass,mass,mass,card_union_of_disjoint v.2]
  have q : dark (beforeCut b lo ∪ scope b lo hi) (ink b) =
      dark (beforeCut b lo) (ink b) ∪ dark (scope b lo hi) (ink b) := filter_union ..
  rw [q,dark,dark,card_union_of_disjoint (Disjoint.mono (filter_subset ..) (filter_subset ..) v.2)]
  ring

def work (f : Fees) (b : Board) (D : Factors F) (w : Mem ℕ) (S : Finset ℕ) :=
  ∑ j ∈ S, weight (baseQ f) b D w j

def flat (f : Fees) := baseN f + 1 + 5*baseN f*block f
def volume (f : Fees) (b : Board) (D : Factors F) (w : Mem ℕ) (S : Finset ℕ) (n : ℕ) :=
  n*flat f + mass S b f + work f b D w S

theorem volume_next (z : lo ≤ hi) :
    volume f₀ b D w (beforeCut b hi) (n+1) = volume f₀ b D w (beforeCut b lo) n +
      effort f₀ b (scope b lo hi) (total f₀ b D w lo hi) := by
  have v := begin_next (b:=b) z
  have a₁ : work f₀ b D w (beforeCut b hi) = work f₀ b D w (beforeCut b lo)+total f₀ b D w lo hi := by
    rw [← v.1,work,sum_union v.2];rfl
  rw [volume,volume,a₁,mass_next z,flat,effort];ring

def fare (f : Fees) (v n : ℕ) (τ : ℝ) :=
  (↑(2*heap f+5):ℝ)*(100*v*τ)+n

theorem sum_eq (v : Division b d) (l : n ≤ d.1) :
    sum f₀ b D w d τ n = fare f₀ (volume f₀ b D w (beforeCut b (bar d n)) n) n τ := by
  induction n with
  | zero =>
    have a : beforeCut b (bar d 0) = ∅ := by
      rw [v.bottom]
      exact eq_empty_of_forall_notMem fun _ y => (mem_filter.mp y).2.not_ge
        (col.mp (sites_col (mem_filter.mp y).1)).2
    simp [sum,fare,volume,a,mass,work,dark]
  | succ n ih =>
    have u : sum f₀ b D w d τ (n+1) = sum f₀ b D w d τ n +
        cost f₀ b D w (bar d n) (bar d (n+1)) τ := sum_range_succ .. 
    rw [u,ih (Nat.le_of_succ_le l),volume_next (v.step _ l),cost,estimate,budget,fare,fare]
    push_cast;ring

end Alight
end NR15.Gate
