import NR15.Gate.Select
import NR15.Expense.Measure
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j p q r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}
variable {b c : Board} {t : Tape} {m₀ : Mem Bool} {β : Bool}
open Run
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool} {z : ℕ × Mem ℕ}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}

open WP
def band (b : Board) (lo hi : ℕ) (β : Bool) (i : ℕ) :=
  active b i && decide (lo ≤ i) && decide (i < hi) && (β || hue b i)
def panel (b : Board) (lo hi : ℕ) : Rows :=
  (extract (band b lo hi true) (extent b),extract (band b lo hi false) (extent b))
def region (b : Board) (lo hi : ℕ) (β : Bool) :=
  (pane (rows b) lo hi).filter fun i => β || hue b i

theorem in_region :
    i ∈ region b lo hi β ↔ (i ∈ pane (rows b) lo hi ∧ (β = true ∨ hue b i = true)) := by
  simp [region]
theorem region_small (h : i ∈ region b lo hi β) : i < extent b :=
  (row.mp (mem_pane.mp (in_region.mp h).1).1).1
theorem displayed (b : Board) (lo hi : ℕ) (β : Bool) :
    Entries (region b lo hi β) (side (panel b lo hi) β) := by
  rw [show side (panel b lo hi) β = extract (band b lo hi β) (extent b) by cases β <;> rfl]
  apply extract_spec
  intro i
  simp [in_region,mem_pane,row,band,and_assoc]
theorem panel_width (b : Board) (lo hi : ℕ) (β : Bool) :
    (side (panel b lo hi) β).1 ≤ extent b := (displayed ..).count fun _ h => region_small h
theorem panel_seen (b : Board) (lo hi : ℕ) :
    Seen (pane (rows b) lo hi) (hue b) (panel b lo hi) := by
  intro i h β x
  apply ((displayed ..).mem _).mp
  refine in_region.mpr ⟨h,?_⟩
  cases β <;> simp_all
theorem source_rows (b : Board) : rows b \ cols b = pane (rows b) 0 (sources b) := by
  ext i
  simp only [mem_sdiff,col,mem_pane,zero_le,true_and]
  exact and_congr_right fun h => by simp [h] 
theorem valid (b : Board) :
    Source.Valid (rows b) (cols b) (hue b) (panel b 0 (sources b)) := by
  constructor
  · rw [source_rows];exact panel_seen _ _ _
  intro β i h
  rw [source_rows]
  exact (in_region.mp ((displayed ..).atIndex h)).1
theorem window (h : sources b ≤ lo) (g : lo ≤ hi) :
    Window (rows b) (cols b) (hue b) lo hi (panel b lo hi) :=
  ⟨g,fun _ x => col.mpr ⟨(mem_pane.mp x).1,h.trans (mem_pane.mp x).2.1⟩,panel_seen _ _ _,
    fun _ _ w => (in_region.mp ((displayed ..).atIndex w)).1,fun β => (displayed _ _ _ β).order⟩

theorem quick_panel :
    Quick F (fun x : Board × ℕ × ℕ => extent x.1) (fun x => panel x.1 x.2.1 x.2.2) := by
  have h (β : Bool) := quick_extract (F:=F) (n:=fun x : Board × ℕ × ℕ => extent x.1)
    (g:=fun x => band x.1.1 x.1.2.1 x.1.2.2 β x.2) (by circuit) (by cases β <;> circuit)
  exact (h true).pair (h false)


end NR15.Gate
