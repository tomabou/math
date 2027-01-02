import NR15.Alight.Value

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

open scoped Classical

def scope (b : Board) (lo hi : ℕ) := pane (sites b) lo hi
def hit (b : Board) (D : Factors F) (w : Mem ℕ) (i k : ℕ) :=
  decide (k < cutoff b w i ∧ Lit b D i (spot b w i k))

def wire (b : Board) (w : Mem ℕ) (lo : ℕ) (C : Columns F) (j k : ℕ) :=
  let i := spot b w j k
  if decide (k < cutoff b w j) && decide (lo ≤ i) &&
      decide (lo ≤ chief b i) && decide (C j i ≠ 0) then chief b i else j

def Shown (b : Board) (D : Factors F) (lo hi : ℕ) (C : Columns F) :=
  ∀ j ∈ scope b lo hi, ∀ i, Reached b D i → lo ≤ i → i < j → C j i = axis b D j i

def Passed (b : Board) (D : Factors F) (lo : ℕ) (K : Mem ℕ) :=
  ∀ i ∈ sites b, i < lo → K i = tip b D i

theorem enabled (g : upper b D w) (y : j ∈ scope b lo hi) (l : sources b ≤ lo)
    (z : k < cutoff b w j) (u : lo ≤ spot b w j k) :
    let i := spot b w j k
    i ∈ cols b ∧ i < j ∧ chief b i < j ∧ chief b i ∈ sites b := by
  have h := section_iff.mp (spot_in z)
  have t := h.2.1.trans_le (g _ (sites_col (mem_pane.mp y).1)).2
  have v := col.mpr ⟨h.1,l.trans u⟩
  exact ⟨v,t,((origin b).low _ v).trans_lt t,chief_mem v⟩

theorem wire_ne (g : upper b D w) (y : j ∈ scope b lo hi) (l : sources b ≤ lo)
    (m : wire b w lo C j k ≠ j) :
    let i := spot b w j k
    k < cutoff b w j ∧ lo ≤ i ∧ lo ≤ chief b i ∧ C j i ≠ 0 ∧ wire b w lo C j k = chief b i ∧
      i ∈ cols b ∧ i < j ∧ chief b i < j ∧ chief b i ∈ scope b lo hi := by
  unfold wire at m ⊢
  dsimp only at m ⊢
  split
  next a =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at a
    obtain ⟨⟨⟨v,o⟩,x⟩,p⟩ := a
    obtain ⟨s,r,t₀,y₀⟩ := enabled g y l v o
    exact ⟨v,o,x,p,rfl,s,r,t₀,mem_pane.mpr ⟨y₀,x,t₀.trans (mem_pane.mp y).2.2⟩⟩
  next z => exact (m (ite_eq_right z)).elim

theorem sees (f₀ : Firm b D) (g : upper b D w) (l : sources b ≤ lo)
    (s : Shown b D lo hi C) (y : j ∈ scope b lo hi) :
    Sponsor.sees (wire b w lo C) (hit b D w) (value b D w) j k = true ↔
    k < cutoff b w j ∧ Lit b D j (spot b w j k) := by
  rw [Sponsor.sees];split
  · exact decide_eq_true_iff
  next m =>
    obtain ⟨v,z,_,w₀,e,p,r,_⟩ := wire_ne g y l m
    rw [e,decide_eq_true_eq,value_iff g ((origin b).mem _ p),(f₀.alias p).2]
    refine ⟨fun a => ⟨v,a,?_⟩,fun a => a.2.1⟩
    exact (s j y _ a z r) ▸ w₀

theorem results (Q : ℕ) (f₀ : Firm b D) (g : upper b D w) (l : sources b ≤ lo)
    (s : Shown b D lo hi C) :
    Sponsor.Results (scope b lo hi) (length Q b w) (wire b w lo C)
      (hit b D w) (value b D w) := by
  constructor
  · exact fun j y => (value_le f₀ g (sites_col (mem_pane.mp y).1)).trans (Nat.le_add_right ..)
  · intro j y k u
    obtain ⟨v,e,_⟩ := positive f₀ g (sites_col (mem_pane.mp y).1) u
    exact (sees f₀ g l s y).mpr ⟨v,e⟩
  intro j y k h₀
  by_contra! e
  obtain ⟨v,m⟩ := (sees f₀ g l s y).mp (Bool.eq_true_of_not_eq_false e)
  have r := sites_col (mem_pane.mp y).1
  have x := (value_iff g r).mpr (.step m.1 r m.2)
  have t := min_first m v
  rw [Sponsor.real,ite_eq_right x.ne'] at h₀;omega

end Alight
end NR15.Gate
