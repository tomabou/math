import NR15.Blank.Spending
import NR15.Blank.Depth
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Blank


open NR53 NR53.Branched NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Nested NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open Finset Matrix Skew
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n o j t u k m : ℕ}
  {θ ρ φ : Fin n → Fin n} {π χ τ : Fin n → ℤ}
  {Q : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {c d a b : Upper (Fin n)} {α : Spin.Structure (Fin n)} {l : ℤ}
  {I : Finset ℕ} {ζ : Fin n} {x : Gauge} {w : Set (Fin n) → Prop}

open NR53.Repair.Actual NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
open NR15.Flag.Lobby
variable [NeZero n] {μ : Replace.Packet F} {δ : Fin n → Bool}
  {N H A B : ℕ}

def record (w : Set (Fin n) → Prop) (μ : Replace.Packet F) (i : Fin n) (k : ℕ) :=
  if i ∈ Old.area n μ k ∧ w (Old.area n μ k) then (μ.2.1.2 k).2.2.2.1.toNat else 0

theorem stored (w : Set (Fin n) → Prop) (r : Ripe c)
    (q : Upper.Kept (orderTag n μ).Known true o c θ π τ χ Q A₀)
    (odd : ∀ i, χ i % 2 = 1) :
    ∑ k ∈ range c.nodes, record w μ ζ (o+k) = spent w ζ c := by
  induction c generalizing o τ Q A₀ with
  | real α =>
    have t : (Upper.real α).nodes = 0 := r
    rw [t,range_zero,sum_empty,spent]
  | cut => rw [Upper.nodes,range_zero,sum_empty,spent]
  | merge c d f g =>
    obtain ⟨P,R,G,H,p,h,e,_⟩ := fork q
    rw [Upper.nodes,sum_range_add,spent,f r.1 p,← g r.2 h]
    simp only [add_assoc]
  | rise l c ih =>
    obtain ⟨ticket,b,_⟩ := (peak odd q).lock
    obtain ⟨_,_,_,_,_,p,_,_,_,_,_,_,_,_,_,e,_⟩ := b
    have a : Old.area n μ (o+c.nodes) = c.zone := Set.ext e.area
    have y : (μ.2.1.2 (o+c.nodes)).2.2.2.1 = l := e.time
    rw [Upper.nodes,sum_range_succ,spent,ih r p]
    unfold record
    rw [a,y]

theorem recorded (w : Set (Fin n) → Prop) (r : Ripe c)
    (q : Upper.Kept (orderTag n μ).Known true 0 c θ π τ χ Q A₀)
    (odd : ∀ i, χ i % 2 = 1) (cnt : μ.1 = c.nodes) :
    amount n μ δ (fun L _ => w L) ζ = spent w ζ c := by
  have g := stored (ζ:=ζ) w r q odd
  simp only [zero_add] at g
  unfold amount
  rw [cnt]
  exact g

theorem total (r : Ripe c)
    (q : Upper.Kept (orderTag n μ).Known true 0 c θ π τ χ Q A₀)
    (odd : ∀ i, χ i % 2 = 1) (cnt : μ.1 = c.nodes) :
    allowance μ ζ.val = spent (fun _ => True) ζ c := by
  rw [←time_all (χ:=fun _ => true)]
  exact recorded (fun _ => True) r q odd cnt


end NR15.Blank
