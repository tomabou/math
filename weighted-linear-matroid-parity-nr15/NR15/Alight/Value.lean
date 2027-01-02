import NR15.Alight.Tip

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

def length (Q : ℕ) (b : Board) (w : Mem ℕ) (j : ℕ) := cutoff b w j + (2*Q+1)
def value (b : Board) (D : Factors F) (w : Mem ℕ) (j : ℕ) :=
  if tip b D j = 0 then 0 else cutoff b w j + 1 - countAt b (tip b D j) (ink b j)

theorem lit_rank (g : Firm b D) (r : upper b D w) (v : j ∈ cols b)
    (y : Lit b D j i) :
    ∃ k < cutoff b w j, spot b w j k = i := by
  have l := (lit_tip y).trans_le (r _ v).1
  have t : ink b j = true ∨ hue b i = true := by
    have u := g.pure _ v _ y.1.member y.2
    cases h : ink b j <;> cases f : hue b i <;> simp_all only [Bool.false_eq_true,true_or,
      or_true,ne_eq,not_true_eq_false]
  obtain ⟨a,h,e⟩ := ((listing b (ink b j)).mem _).mp
    (section_iff.mpr ⟨y.1.member,(row.mp y.1.member).1,t⟩)
  have s : a < cutoff b w j := (rank_spec h).mpr (by rwa [e])
  refine ⟨cutoff b w j-(a+1),by omega,?_⟩
  rw [spot,show cutoff b w j - (cutoff b w j - (a+1)+1) = a by omega,e]

theorem value_iff (r : upper b D w) (v : j ∈ cols b) :
    0 < value b D w j ↔ Reached b D j := by
  rw [← tip_iff v,value]
  have m : countAt b (tip b D j) (ink b j) ≤ cutoff b w j := count_mono (r _ v).1
  split <;> omega

theorem detected (g : Firm b D) (r : upper b D w) (v : j ∈ cols b)
    (h₁ : 0 < tip b D j) :
    ∃ k < cutoff b w j, value b D w j = k+1 ∧ spot b w j k + 1 = tip b D j := by
  obtain ⟨k,l,e⟩ := lit_rank g r v (tip_lit h₁)
  refine ⟨k,l,?_,by omega⟩
  have t := spot_count l
  rw [show spot b w j k+1 = tip b D j by omega] at t
  rw [value,ite_eq_right h₁.ne'];omega

theorem value_le (g : Firm b D) (r : upper b D w) (v : j ∈ cols b) :
    value b D w j ≤ cutoff b w j := by
  by_cases y : tip b D j = 0
  · simp [value,y]
  obtain ⟨k,l,p,_⟩ := detected g r v (Nat.pos_of_ne_zero y)
  omega

theorem positive (g : Firm b D) (r : upper b D w) (v : j ∈ cols b)
    (z : value b D w j = k+1) :
    k < cutoff b w j ∧ Lit b D j (spot b w j k) ∧ spot b w j k + 1 = tip b D j := by
  have a : 0 < tip b D j := (tip_iff v).mpr ((value_iff r v).mp (by omega))
  obtain ⟨m,l,p,e⟩ := detected g r v a
  have w₀ : k = m := by omega
  subst m
  exact ⟨l,by rw [show spot b w j k = tip b D j-1 by omega];exact tip_lit a,e⟩

theorem min_first (z : Lit b D j (spot b w j k)) (m : k < cutoff b w j) :
    value b D w j ≤ k+1 := by
  have t := spot_count m
  have f := count_mono (b:=b) (β:=ink b j) (lit_tip z)
  rw [Nat.succ_eq_add_one] at f
  rw [value];split <;> omega

def decode (b : Board) (w : Mem ℕ) (j m : ℕ) :=
  if 1 < m then spot b w j (m-2) + 1 else 0

theorem decode_value (g : Firm b D) (r : upper b D w) (v : j ∈ cols b) :
    decode b w j (value b D w j+1) = tip b D j := by
  rw [decode];split
  next y => exact (positive g r v (k:=value b D w j + 1 - 2) (by omega)).2.2
  next y => by_contra n; have z := (value_iff r v).mpr ((tip_iff v).mp (Nat.pos_of_ne_zero (Ne.symm n))); omega

end Alight
end NR15.Gate
