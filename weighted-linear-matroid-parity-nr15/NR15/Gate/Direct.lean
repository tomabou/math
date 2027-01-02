import NR15.Gate.Zone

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

structure Rates (u : Spec) (D : Factors F) (δ : ℝ) (w₀ : ℕ) (τ : ℝ) : Prop where
  frame : Frame (tall u) (short u) (chunk u) (scale u) τ
  heap : (height u:ℝ) ≤ τ
  sq : scale u * scale u ≤ 16 * short u
  size : Size (short u) (chunk u) τ δ w₀ (dims u D)

def span (u : Spec) := spanAt (tall u) (short u)
def bulk (u : Spec) := batch (tall u) (chunk u)
def price₀ (u : Spec) (τ : ℝ) := price (tall u) (chunk u) τ
def drift₀ (u : Spec) (τ : ℝ) := drift (scale u) τ

namespace Design
variable (h : Design u b D t d a)
theorem tuned (v : j < d.1) (e : Rates u D δ w₀ τ)
    (rate : (sens.width x₀:ℝ) ≤ τ) :
    Tuned (tall u) (short u) (chunk u) (scale u) τ δ w₀ (h.zone x₀ v) sens (machine u b D) :=
  ⟨e.heap,rate,le_rfl,e.frame.drift_le,rfl,padded _ _ _,
    fun β => (panel_width _ _ _ β).trans h.shape.bound,e.size⟩

theorem stat (e : Rates u D δ w₀ τ) (n : ℕ) (l : n ≤ tall u) (v : d.1 ≤ 10*scale u) :
    Stat (tall u) (short u) (scale u) h.model d.1 n (amount b d d.1) := by
  refine ⟨rfl,h.shape.start,le_rfl,v,l,fun _ => le_rfl,?_,e.sq⟩
  intro β
  rw [amount,h.groups.top]
  exact (h.shape.count β).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem circuit (e : Rates u D δ w₀ τ) (slack : 0 < δ) (rate : (sens.width x₀:ℝ) ≤ τ)
    (w : Diagonal b D d (sens.value x₀)) (v : d.1 ≤ 10*scale u) (z : Mem (Msg F)) :
    Circuit sens (kernel F) w₀ slack (rack u b D t d a x₀ z)
      (bulk u) (price₀ u τ) (drift₀ u τ) h.model a.1 a.2 (span u) h.level (amount b d) := by
  refine ⟨h.stock,h.bottom,rfl,e.frame.batch_pos,e.frame.drift_le,?_,?_⟩
  · exact e.frame.source ((h.stat e 0 (Nat.zero_le _) v).width e.frame) e.heap
  intro j g
  refine ⟨h.zone x₀ g,machine u b D,_,rfl,h.installed g w,h.delivers g x₀,?_,
    (h.tuned g e rate).limits e.frame slack,h.width g x₀⟩
  exact cardAt g u b D t a x₀
end Design

end NR15.Gate
