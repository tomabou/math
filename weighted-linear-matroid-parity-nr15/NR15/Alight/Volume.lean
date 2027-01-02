import NR15.Alight.Rent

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

theorem smaller : pending b lo hi L₀ β ⊆ Sponsor.rest (scope b lo hi) L₀ :=
  filter_subset ..

theorem pending_le (β : Bool) :
    (pending b lo hi L₀ β).card * (2*size f₀ β) ≤ mass (scope b lo hi) b f₀ := by
  have z : pending b lo hi L₀ β ⊆ scope b lo hi := smaller.trans (filter_subset ..)
  cases β
  · exact le_trans (Nat.mul_le_mul_right _ (card_le_card z)) (Nat.le_add_right ..)
  have y : pending b lo hi L₀ true ⊆ dark (scope b lo hi) (ink b) :=
    fun _ m => mem_dark.mpr ⟨z m,(mem_filter.mp m).2⟩
  exact le_trans (Nat.mul_le_mul_right _ (card_le_card y)) (Nat.le_add_left ..)

theorem cells (y : Normal b w) (v : Fit (baseN f₀) (baseQ f₀) b)
    (q : Quoted f₀ D δ k τ) (β : Bool)
    (g₀ : Sponsor.count (scope b lo hi) L₀ (length (baseQ f₀) b w) rate g ≤ baseN f₀ + 2*m) :
    Buckets.cells (send (job (raw f₀ b D x₀ w lo K) hi rate L₀ g) β) ≤
    2*effort f₀ b (scope b lo hi) m := by
  let a₁ := raw f₀ b D x₀ w lo K
  let z := job a₁ hi rate L₀ g
  let β₀ := pending b lo hi L₀ β
  let g₁ := Sponsor.want (length (baseQ f₀) b w) rate g
  have p₀ := (supports (rate:=rate) (g:=g) (D:=D) (x₀:=x₀) (K:=K)
    (lo:=lo) (hi:=hi) (L₀:=L₀) y β (f₀:=f₀)).cells (sl:=seq b β) (dr:=motor a₁) (q.pos β)
  have v₁ : (seq b β).1 + size f₀ β ≤ 5*baseN f₀ := by
    have l : (seq b β).1 ≤ baseN f₀ := (panel_width ..).trans v.bound
    have := q.bound β
    omega
  refine p₀.trans ?_
  have t₀ : (∑ i ∈ β₀, g₁ i) ≤ baseN f₀ + 2*m := (Sponsor.load_mono smaller).trans g₀
  have t₁ : β₀.card * (2*size f₀ β) ≤ mass (scope b lo hi) b f₀ := pending_le β
  have t₂ := Nat.mul_le_mul_right (block f₀) v₁
  change ((∑ i ∈ β₀, g₁ i) + β₀.card*(2*size f₀ β) +
    ((seq b β).1+size f₀ β)*block f₀) ≤ _
  unfold effort;omega

theorem bills (y : Normal b w) (v : Fit (baseN f₀) (baseQ f₀) b)
    (q : Quoted f₀ D δ k τ)
    (g₀ : Sponsor.count (scope b lo hi) L₀ (length (baseQ f₀) b w) rate g ≤ baseN f₀ + 2*m) :
    let z := job (raw f₀ b D x₀ w lo K) hi rate L₀ g
    charge F X δ k z (bundle z) (budget f₀ b (scope b lo hi) m τ) := by
  refine ⟨rfl,fun β => ?_⟩
  rw [get_bundle]
  exact Buckets.realized (kernel F) q.price (q.enough β) q.base
    (budget_batch q.base (cells y v q β g₀) v.bound)

def weight (Q : ℕ) (b : Board) (D : Factors F) (w : Mem ℕ) :=
  Sponsor.real (length Q b w) (value b D w)
def total (f : Fees) (b : Board) (D : Factors F) (w : Mem ℕ) (lo hi : ℕ) :=
  ∑ i ∈ scope b lo hi, weight (baseQ f) b D w i
def estimate (f : Fees) (b : Board) (D : Factors F) (w : Mem ℕ) (lo hi : ℕ) (τ : ℝ) :=
  budget f b (scope b lo hi) (total f b D w lo hi) τ

end Alight
end NR15.Gate
