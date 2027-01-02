import NR15.Root.DisplayPure

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Display
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Hall Pipe
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {ι : I → ℕ} {χ : I → Bool} {W S U : Finset I} {K : Matrix I I F}
  {x y : I} {f : I → F} {h : I → I} {ρ : I → ℕ} {u : Flag.Note I F}
  {L N : Flag.Sequence I F} {A : Wires.Result F} {e : ℕ → Role I F}
  {B C : Gate.Board} {D : Port.Factors F} {z z' : Carrier.Notes F}
  {R V T H J E P : Finset ℕ} {i j k l m n a t b : ℕ} {r g : ℕ → ℕ}
open Carrier
variable {α β : Bool}  {p q Z : ℕ}

variable (v : Panel ι χ m z e R V r B)
  (d : Printed K W ι χ m (Gate.extent B) z D)
  (w : Ground W e R V)
include v d w

def Focus (B : Gate.Board) (H : Finset ℕ) (t : ℕ) :=
  ∀ i, Gate.existsAt B i t = true ↔ i ∈ H

def tip (ι : I → ℕ) (χ : I → Bool) (x : I) (t : ℕ) : Gate.Target := ((ι x,χ x),t)

variable {τ : Gate.Tape} (f₀ : Focus B (plus r R) t)
    (h₀ : Gate.target τ j = tip ι χ x t) (x₀ : x ∈ W)
include f₀ h₀ x₀

omit v d w x₀ in
theorem end_off : Ends (Gate.rows B) (plus r R) (Gate.endpoint B D τ j) := by
  intro i _ k
  rw [Gate.endpoint,h₀,tip,ite_eq_right (mt (f₀ i).mp k)]

theorem Panel.end_at (i₀ : i ∈ R) :
    Gate.endpoint B D τ j (r i) = K (Hall.out e i) x := by
  have u := d.value _ (w.out _ i₀) (.unit (S:=W) x₀) (Subset.refl _)
  rw [dot_axis] at u
  rw [Gate.endpoint,h₀,tip,v.out _ i₀,ite_eq_left ((f₀ _).mpr (lift i₀))]
  exact u

omit w in
theorem Panel.end_blank (i₀ : i ∈ R) (p : r i ≠ i) :
    Gate.endpoint B D τ j i = 0 := by
  rw [Gate.endpoint,h₀,tip,(v.proxy _ i₀ p).1,ite_eq_left ((f₀ _).mpr (more i₀))]
  change Port.access D (m+r i) (ι x) = 0
  rw [d.mock _ (Gate.row.mp (v.active (lift i₀))).1,
    ite_eq_right ((d.scope _ x₀).trans_le (Nat.le_add_right _ _)).ne]

theorem Panel.end_flow : Pipe.Flow R r (terminal K e x) (Gate.endpoint B D τ j) :=
  ⟨fun _ y => v.end_at d w f₀ h₀ x₀ y,fun _ y p => v.end_blank d f₀ h₀ x₀ y p⟩

theorem Panel.end_tone :
    Colored (Gate.rows B) (Gate.hue B) (Gate.endpoint B D τ j) (Gate.color τ j) := by
  intro i y u
  have a : i ∈ plus r R := by_contra fun n => u (end_off f₀ h₀ i y n)
  rcases v.cases a with ⟨l,p,rfl⟩|⟨p,n⟩
  · rw [v.end_at d w f₀ h₀ x₀ p] at u
    rw [v.hue _ p,Gate.color,h₀]
    change χ (Hall.out e l) ≠ χ x
    have := d.grade _ _ u
    rw [this]
    cases χ (Hall.out e l) <;> decide
  exact (u (v.end_blank d f₀ h₀ x₀ p n)).elim

end NR15.Root.Display
