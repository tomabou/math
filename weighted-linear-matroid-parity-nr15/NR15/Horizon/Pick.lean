import NR15.Horizon.Reserve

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

variable {b₀ : Board} {u₀ : ℕ} {v₀ : Verdict}
variable {a₁ : Meter} {m₁ : Mem Bool} {s₀ : ℕ} {t' : Tape}
variable {g₀ : Horizon.Frame u b c D D' t a₁} {z : Alight.Result} {z₁ : ℝ}

namespace Horizon
variable {g : Prepared u b c D D' t a₁ d sens x₀ δ k τ}
  {r₁ : j ≤ tests t + 1} {w₁ : Archive b D a}
  {p₀ : Complete (part b c a₁ j) D' z}
abbrev Mode (F X : Type) := Desk F X × Tags × ℕ
def choose (v : Mode F X × ℕ) :=
  decide (charge v.1.1.1.1 v.1.1.2.1.2.2 v.2 ≤ v.1.2.2)
def budget (v : Mode F X) := tests v.1.2.1.2.1+1
def pick (v : Mode F X) := seek choose v (budget v)
def pickAt (z : Desk F X) (a : Tags) (n : ℕ) := pick (z,a,n)
def assemble (v : Mode F X) : Job F X := (v.1,v.2.1,pick v)
def failed (r : Report F) (n j : ℕ) := decide (r.1.1.1.2 = 0) && decide (j < n)

theorem quick_pick :
    Quick F (fun x : Mode F X => budget x + 1) assemble := by
  let n := fun x : Mode F X => budget x + 1
  have f₁ : Quick F (fun _ : Mode F X × ℕ => 0) choose :=
    Quick.fixed _ (by circuit)
  have y := Quick.seeked (b:=fun _ => 0) f₁ (show Fixed F (@budget F X) by circuit)
  have z := Quick.fixed (F:=F) n Fixed.var
  exact z.first.pair (z.second.first.pair (y.enlarge (fun _ => by simp [n])))
  
variable {x₁ : Mode F X}
theorem pick_le (x : Mode F X) : pick x ≤ budget x := seek_le ..
theorem scored (x : Mode F X) :
    credit x.1.1.1 x.1.2.1.2.2 (pick x) ≤ x.2.2 := by
  by_cases e : pick x = 0
  · rw [credit,ite_eq_left e];exact Nat.zero_le _
  rw [credit,ite_eq_right e]
  exact of_decide_eq_true ((seek_spec choose x (budget x)).1 (Nat.pos_of_ne_zero e))

theorem lower {x : Mode F X} (l : i < budget x) (n₁ : pick x ≤ i) :
    x.2.2 < charge x.1.1.1 x.1.2.1.2.2 i := by
  exact lt_of_not_ge fun z => n₁.not_gt ((seek_spec choose x (budget x)).2 _ l (decide_eq_true z))

theorem signal (v : Chosen b D t P i r₀.1) :
    r₀.1.1.2 = 0 ↔ i = 0 := by
  rw [v.result,progress]
  split <;> simp_all

theorem Found.index (z₀ : Gate.Found b c D' t P i v₀ a₁ m mask) : receipt t i ≤ tests t := by
  obtain ⟨_,l,v,_⟩ := z₀.through
  exact v.trans l

theorem delay {p : Finset ℕ} {l : ℕ} {v : Verdict} {t₀ : ℕ}
    (x : Mode F X) (e : x.1.2.1.2.1 = t) (y : x.1.2.1.2.2 = a₁)
    (s : x.1.1.1 = u) (q : Trial g r₁ w₁ p₀ T P 0 r₀) (w₂ : j = pick x)
    (m₁ : j < tests t + 1)
    (z₀ : Gate.Found b c D' t p l v a₁ t₀ mask) :
    x.2.2 < charge u a₁ (receipt t l) := by
  rw [← s,← y];apply lower
  · unfold budget;rw [e];exact Nat.lt_succ_of_le (Found.index z₀)
  rw [← w₂]
  rcases z₀.chosen.correct with ⟨h,_,_⟩|⟨k,l',h,_,f⟩
  · rw [receipt,ite_eq_left h];omega
  rw [receipt,h,ite_eq_right (Nat.succ_ne_zero k),Nat.succ_sub_one]
  exact le_of_not_gt fun r =>
    ((g.toFrame.failed r₁ p₀.live q.1 rfl).2 k (lt_min r l')) _ f.sub f.ok
end Horizon

end NR15.Gate
