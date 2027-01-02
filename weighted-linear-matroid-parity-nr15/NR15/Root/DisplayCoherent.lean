import NR15.Root.DisplayCredit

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
  {x y : I} {f : I → F} {h : I → I} {ρ : I → ℕ} 
  {L N : Flag.Sequence I F} {A : Wires.Result F} {e : ℕ → Role I F}
  {B C : Gate.Board} {D : Port.Factors F} {z z' : Carrier.Notes F}
  {R V T H J E P : Finset ℕ} {i j k l m n a t b : ℕ} {r g : ℕ → ℕ}
open Carrier
variable {α β : Bool}  {p q Z : ℕ}

variable {Y Y' : Cards F} {τ : Gate.Tape} {ends : Bool → I} {mask : Mem Bool}

variable {B' : Gate.Board} {Y₀ : Cards F} {z₀ : Notes F}

def Coherent (K : Matrix I I F) (W : Finset I) (ι : I → ℕ) (χ : I → Bool)
    (m : ℕ) (z : Notes F) (B : Gate.Board) :=
  ∀ ⦃z'⦄, Credit z z' (m+Gate.extent B) → ∀ ⦃D⦄,
    Printed K W ι χ m (Gate.extent B) z' D → Gate.Alight.Firm B D

variable (v : Snapshot ι χ m z e H V r B Y l t)
    (u : Ground W e H (V ∩ H))
    (w : Printed K W ι χ m (Gate.extent B) z D)
include v u

theorem Snapshot.whole (b : Gate.rows B = plus r H) : Coherent K W ι χ m z B := by
  intro z' h D f
  have x := v.credit (Credit.refl.trans h (Nat.add_le_add_left v.short _))
  exact x.panel.firm f u b

include w
theorem Snapshot.pure (d : i ∈ plus r (V ∩ H)) :
    Colored (Gate.rows B) (Gate.hue B) (Gate.axis B D i) (Gate.ink B i) := by
  intro j b q
  have a : Gate.gate B i j = true := by
    by_contra n
    exact q (ite_eq_right n)
  exact v.panel.purity w u i d j (v.window.path _ d j a) q

theorem Snapshot.same (d : i ∈ plus r (V ∩ H)) (a : j ∈ plus r (V ∩ H))
    (g : Gate.family B i = Gate.family B j) :
    Gate.ink B i = Gate.ink B j ∧ ∀ k ∈ Gate.rows B, Gate.axis B D i k = Gate.axis B D j k := by
  obtain ⟨y,h⟩ := v.panel.same w u d a g
  refine ⟨y,?_⟩
  intro k _
  by_cases c : k ∈ plus r H
  · exact h k c
  rw [Gate.axis,Gate.axis,ite_eq_right (mt (v.window.path i d k) c),
    ite_eq_right (mt (v.window.path j a k) c)]

end NR15.Root.Display
