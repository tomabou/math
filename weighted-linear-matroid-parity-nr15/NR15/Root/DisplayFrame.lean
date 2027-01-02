import NR15.Root.DisplayMoves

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

variable {Y Y' : Cards F} {τ : Gate.Tape} {ends : Bool → I} {mask : Mem Bool}

/-- A view during a speculative search, including all its ghosts. -/
structure Snapshot (ι : I → ℕ) (χ : I → Bool) (m : ℕ) (z : Notes F)
    (e : ℕ → Role I F) (H V : Finset ℕ) (r : ℕ → ℕ) (B : Gate.Board)
    (Y : Cards F) (l t : ℕ) : Prop where
  panel : Panel ι χ m z e H (V ∩ H) r B
  label : Labels ι χ m e H r B Y
  focus : Focus B (plus r H) t
  window : Window B H (V ∩ H) r
  size : ∀ i ∈ plus r H, i < l
  short : l ≤ Gate.extent B
  units : Gate.sources B ≤ l

variable (v : Snapshot ι χ m z e H V r B Y l t)
include v

theorem Snapshot.trim (p : Gate.Settled B D mask) (k : J ⊆ H)
    (y : Gate.rows (Gate.keep B mask) ∩ plus r H = plus r J) :
    let B' := Gate.keep B mask
    Panel ι χ m z e J (V ∩ J) r B' ∧ Labels ι χ m e J r B' Y ∧
      Focus B' (plus r J) t ∧ ∀ i ∈ plus r J, i < l := by
  intro B'
  have u := mono (r:=r) k
  have g := Preserves.keep (u.trans v.panel.active) (y.symm.subset.trans inter_subset_left)
  have h := (v.panel.restrict k).transfer g
  rw [inter_assoc,inter_eq_right.mpr k] at h
  refine ⟨h,(v.label.restrict k).transfer g (fun _ _ => rfl),?_,fun _ d => v.size _ (u d)⟩
  intro i
  rw [← y,mem_inter,← v.focus i,Gate.existsAt_iff,Gate.existsAt_iff]
  constructor
  · exact fun q => ⟨q.1,p.mem q.1,q.2⟩
  exact fun q => ⟨q.1,q.2.2⟩

theorem Snapshot.use (d : Printed K W ι χ m (Gate.extent B) z D)
    (w : Ground W e H (V ∩ H)) (x₀ : ∀ y, ends y ∈ W)
    (a₀ : Triangle R V (logical K e (incoming e)))
    (a₁ : Exposed R V (logical K e (incoming e)) H)
    (p₀ : Gate.target τ (Gate.trial τ j).2.1 = tip ι χ (ends true) t)
    (p₁ : Gate.target τ (Gate.trial τ j).2.2 = tip ι χ (ends false) t) :
    Scene R V (logical K e (incoming e)) (terminal K e (ends true)) (terminal K e (ends false))
      (Gate.rows B) (Gate.cols B) (Gate.axis B D)
      (Gate.leftOf B D τ j) (Gate.rightOf B D τ j) H r :=
  v.panel.scene d w x₀ a₀ a₁ v.window v.focus p₀ p₁

end NR15.Root.Display
