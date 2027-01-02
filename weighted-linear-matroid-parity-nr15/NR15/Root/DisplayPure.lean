import NR15.Root.DisplayFlow
import NR15.Balance.Append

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
variable {α β : Bool} {h₀ : ℕ → Finset I → Prop} {p q Z : ℕ}

variable (v : Panel ι χ m z e R V r B)
  (d : Printed K W ι χ m (Gate.extent B) z D)
  (w : Ground W e R V)
include v d w

omit d w in
theorem Panel.cases (h : i ∈ plus r R) :
    (∃ k ∈ R, r k = i) ∨ (i ∈ R ∧ r i ≠ i) := by
  rcases mem_plus.mp h with p|q
  · by_cases t : r i = i
    · exact .inl ⟨i,p,t⟩
    exact .inr ⟨p,t⟩
  exact .inl q

theorem Panel.transitTone (u : j ∈ V) :
    Colored (plus r R) (Gate.hue B) (Gate.axis B D j) (Gate.ink B j) := by
  intro i h p
  rcases v.cases h with ⟨k,t,rfl⟩|⟨t,y⟩
  · rw [Gate.axis,v.access d w u t] at p
    rw [v.hue _ t]
    exact monochrome d.grade (v.input _ u).tone (fun g => p (by rw [g]; split <;> rfl))
  exact (p (v.blank d w u t y)).elim

theorem Panel.relayTone (u : j ∈ V) (a : r j ≠ j) :
    Colored (plus r R) (Gate.hue B) (Gate.axis B D (r j)) (Gate.ink B (r j)) := by
  intro i h p
  rcases v.cases h with ⟨k,t,rfl⟩|⟨t,y⟩
  · exact (p ((v.wire d w u a).blank _ t)).elim
  rw [(v.proxy _ t y).2,(v.echo _ u a).2.1]
  decide

theorem Panel.purity :
    Bipartite (plus r R) (plus r V) (Gate.axis B D) (Gate.hue B) (Gate.ink B) := by
  intro j h
  rcases mem_plus.mp h with p|⟨k,t,rfl⟩
  · exact v.transitTone d w p
  by_cases q : r k = k
  · rw [q]; exact v.transitTone d w t
  exact v.relayTone d w t q

theorem Panel.same (u : i ∈ plus r V) (a : j ∈ plus r V) (f : Gate.family B i = Gate.family B j) :
    Gate.ink B i = Gate.ink B j ∧
      ∀ k ∈ plus r R, Gate.axis B D i k = Gate.axis B D j k := by
  by_cases p : i = j
  · simp [p]
  obtain ⟨x,y,_,t,h,z⟩ := v.copies i u j a p f
  refine ⟨z,?_⟩
  intro k b
  rcases v.cases b with ⟨l,s,rfl⟩|⟨s,c⟩
  · rw [Gate.axis,Gate.axis,h,v.gateCopy _ x _ y t _ s]
  rw [v.blank d w x s c,v.blank d w y s c]

theorem Panel.firm (b : Gate.rows B = plus r R) : Gate.Alight.Firm B D := by
  have c : Gate.cols B = plus r V := by
    rw [← v.cols,← b,inter_eq_left.mpr (Gate.sub _)]
  constructor
  · rw [b,c]; exact v.purity d w
  rw [b,c]
  exact fun _ h _ t => v.same d w h t

end NR15.Root.Display
