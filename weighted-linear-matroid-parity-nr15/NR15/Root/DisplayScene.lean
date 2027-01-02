import NR15.Root.DisplayEnd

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

structure Window (B : Gate.Board) (R V : Finset ℕ) (r : ℕ → ℕ) : Prop where
  unit : Gate.rows B \ Gate.cols B ⊆ plus r R
  path : ∀ j ∈ plus r V, ∀ i, Gate.gate B j i = true → i ∈ plus r R

variable {τ : Gate.Tape} {ends : Bool → I}
variable (v : Panel ι χ m z e H (V ∩ H) r B)
  (d : Printed K W ι χ m (Gate.extent B) z D)
  (w : Ground W e H (V ∩ H))
include v d w

theorem Panel.scene (x₀ : ∀ y, ends y ∈ W)
    (a₀ : Triangle R V (logical K e (incoming e)))
    (a₁ : Exposed R V (logical K e (incoming e)) H)
    (a₂ : Window B H (V ∩ H) r) (f₀ : Focus B (plus r H) t)
    (p₀ : Gate.target τ (Gate.trial τ j).2.1 = tip ι χ (ends true) t)
    (p₁ : Gate.target τ (Gate.trial τ j).2.2 = tip ι χ (ends false) t) :
    Scene R V (logical K e (incoming e)) (terminal K e (ends true)) (terminal K e (ends false))
      (Gate.rows B) (Gate.cols B) (Gate.axis B D)
      (Gate.leftOf B D τ j) (Gate.rightOf B D τ j) H r := by
  have p := v.table d w
  refine ⟨a₀,Gate.triangle _ _,a₁,⟨v.active,a₂.unit,?_⟩,v.cols,end_off f₀ p₀,end_off f₀ p₁,
    ⟨⟨v.toPlaces,?_,p.wire⟩,v.end_flow d w f₀ p₀ (x₀ _),v.end_flow d w f₀ p₁ (x₀ _)⟩⟩
  · intro k b i _ h
    exact ite_eq_right (mt (a₂.path k (v.cols.subset b) i) h)
  intro i u
  refine ⟨?_,(p.flow i u).blank⟩
  intro l b
  rw [(p.flow _ u).copy _ b,upper]
  split
  · rfl
  next n => exact (a₀ _ (mem_inter.mp u).1 _ (a₁.sub b) (not_lt.mp n)).symm

end NR15.Root.Display
