import NR15.Root.DisplayPrinted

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

/-- The exposed positions include all transit positions since the last
success together with surviving positions of the committed prefix. -/
structure Panel (ι : I → ℕ) (χ : I → Bool) (m : ℕ) (z : Notes F)
    (e : ℕ → Role I F) (R V : Finset ℕ) (r : ℕ → ℕ) (B : Gate.Board) : Prop
    extends Places R V r where
  active : plus r R ⊆ Gate.rows B
  transitAt : ∀ i ∈ R, Gate.sources B ≤ i ↔ i ∈ V
  out : ∀ i ∈ R, Gate.outgoing B (r i) = ι (Hall.out e i)
  hue : ∀ i ∈ R, Gate.hue B (r i) = χ (Hall.out e i)
  proxy : ∀ i ∈ R, r i ≠ i → Gate.outgoing B i = m+r i ∧ Gate.hue B i = false
  input : ∀ i ∈ V, Input ι χ z (e i).area (incoming e i) (Gate.incoming B i) (Gate.ink B i)
  echo : ∀ i ∈ V, r i ≠ i → Gate.incoming B (r i) = m+r i ∧ Gate.ink B (r i) = true ∧
    Spare z.1.2 z.1.1 (m+r i)
  keys : Keys V R e r (Gate.family B)
  copies : ∀ i ∈ plus r V, ∀ j ∈ plus r V, i ≠ j → Gate.family B i = Gate.family B j →
    i ∈ V ∧ j ∈ V ∧ (e i).tier ≠ true ∧ (e i).area = (e j).area ∧
    Gate.incoming B i = Gate.incoming B j ∧ Gate.ink B i = Gate.ink B j
  before : ∀ i ∈ R, ∀ j ∈ V, i < j → (e i).area ≠ (e j).area →
    Gate.gate B j (r i) = true
  mask : ∀ i ∈ R, ∀ j ∈ V, (e i).area = (e j).area →
    Gate.gate B j (r i) = false
  feed : ∀ i ∈ R, r i ≠ i → Gate.gate B (r i) i = true
  gateCopy : ∀ i ∈ V, ∀ j ∈ V, (e i).area = (e j).area →
    ∀ k ∈ R, Gate.gate B i (r k) = Gate.gate B j (r k)

structure Ground (W : Finset I) (e : ℕ → Role I F) (R V : Finset ℕ) : Prop where
  out : ∀ i ∈ R, Hall.out e i ∈ W
  input : ∀ i ∈ V, (e i).area ⊆ W

variable (v : Panel ι χ m z e R V r B)
include v

theorem Panel.col (i₀ : i ∈ R) : i ∈ Gate.cols B ↔ i ∈ V := by
  rw [Gate.col,v.transitAt _ i₀,and_iff_right (v.active (more i₀))]

theorem Panel.pure (t : i ∈ plus r V) : i ∈ Gate.cols B := by
  rcases mem_plus.mp t with h|⟨j,h,rfl⟩
  · exact (v.col (v.sub h)).mpr h
  exact Gate.col.mpr ⟨v.active (lift (v.sub h)),
    ((v.transitAt j (v.sub h)).mpr h).trans (v.late _ (v.sub h))⟩

theorem Panel.cols : Gate.cols B ∩ plus r R = plus r V := by
  ext i
  constructor
  · rintro q
    rcases mem_plus.mp (mem_inter.mp q).2 with h|⟨j,h,rfl⟩
    · exact more ((v.col h).mp (mem_inter.mp q).1)
    by_cases u : r j = j
    · rw [u] at q ⊢; exact more ((v.col h).mp (mem_inter.mp q).1)
    exact lift (v.transit _ h u)
  exact fun p => mem_inter.mpr ⟨v.pure p,mono v.sub p⟩

theorem Panel.same_gate (u : i ∈ V) (d : j ∈ V) (t : (e i).area = (e j).area)
    (k₀ : k ∈ R) : Gate.gate B i (r k) = Gate.gate B j (r k) :=
  v.gateCopy i u j d t k k₀

end NR15.Root.Display
