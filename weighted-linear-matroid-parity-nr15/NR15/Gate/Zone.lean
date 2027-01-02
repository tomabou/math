import NR15.Gate.Machine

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
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool} {z : ℕ × Mem ℕ}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line
variable {u : Spec} {d : Split} {a : Tags} {p : Design u b D t d a} {sens : Sensor F X}
  {x₀ : X} {δ τ : ℝ} {w₀ : ℕ}

def inside (b : Board) (d : Split) (j : ℕ) := pane (rows b) (bar d j) (bar d (j+1))
def Diagonal (b : Board) (D : Factors F) (d : Split) (C : Columns F) :=
  ∀ j < d.1, ∀ i ∈ inside b d j, ∀ k ∈ inside b d j, k < i → C i k = axis b D i k
def amount (b : Board) (d : Split) (j : ℕ) := countAt b (bar d j)

namespace Design
variable (h : Design u b D t d a)
def loaded (p : Design u b D t d a) : Back.Shape F :=
  fun i => (kernel F).run (machine u b D) (side (sheet (tall u) (short u) b) (p.model.ink i)) i

theorem data (h : Design u b D t d a) (v : i ∈ cols b) :
    Data (h.loaded i) (axis b D i) := by
  rw [loaded,show h.model.ink i = ink b i from h.ink_at (sub b v)]
  exact kernel_data h.legal h.shape _ v _ _

def zone (h : Design u b D t d a) (x : X) (v : j < d.1) : Zone (h.level j) X where
  top := h.level (j+1)
  ordered := h.groups.step j v
  room := (stripe_next u v).le
  cfg := settings F u b t d a x j
  height := rfl
  scale := rfl
  low := rfl
  high := rfl
  offset := rfl
  read := h.loaded
  cols := fun _ w _ _ => h.data w
  speed := h.pos
  energy := by
    intro β
    change (side (sheet (tall u) (short u) b) β).1 / scale u * scale u ≤ spanAt _ _ β
    rw [padded _ _ _ β]
    exact Nat.div_mul_le_self ..

theorem delivers (v : j < d.1) (x : X) :
    Batch.Correct (h.zone x v) (get (kernel F) (machine u b D) (h.zone x v)) :=
  fun _ _ _ => rfl

theorem installed (v : j < d.1) (w : Diagonal b D d (sens.value x₀)) :
    Installed (h.zone x₀ v) sens a.2 :=
  ⟨rfl,h.shape.cover,window (h.groups.low v.le) (h.groups.step _ v),w j v⟩

theorem width (v : j < d.1) (x : X) :
    Width (h.zone x v) (spanAt (tall u) (short u)) (amount b d j) (amount b d (j+1)) :=
  ⟨fun _ => (padded _ _ _ _).le,fun _ => (count_step _ _ _ _ (h.groups.step j v)).le⟩
end Design

end NR15.Gate
