import NR15.Tier.RaCover
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Spur
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d o i₀ j₀ q c u v : ℕ} [NeZero n]
  {i j : Fin n} {x : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {N H Q : ℕ} {m : Mem Bool} {Z : List (Fin n)}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ

variable {Y : Grid F} {m₁ : ℕ} {e : Bool} {f : ℕ → Fin n} {y₀ : Shear.Chart F}
  {g : ℕ → ℕ} {w : ℕ → ℤ} {value : ℕ → Fin n → ℤ}


/-- A time coordinate carried along each forward chain. A run of
equal pivots may be combined while retaining this certificate. -/
structure Window (n : ℕ) (κ : Replace.Packet F) (value : ℕ → Fin n → ℤ) : Prop where
  forward : ∀ k l, Edge (orderTag n κ) k l → ∀ i, (orderTag n κ).zone k i →
    (κ.2.1.2 k).1 ≠ i.val → (orderTag n κ).zone l i ∧
      value k i = value l i + lengthAt (orderTag n κ) k
  hit : ∀ k < κ.1, ∀ i, (orderTag n κ).col k i ≠ 0 →
    (orderTag n κ).zone k i ∧ beginAt (orderTag n κ) k ≤ value k i ∧
      value k i < beginAt (orderTag n κ) k + 2*lengthAt (orderTag n κ) k

theorem window (fk : Kept (Γ).Known true 0 α π P σ T E) (v : κ.1 = α.nodes) :
    Window n κ (localAt (Γ) P) := by
  have v' : (Γ).count = α.nodes := v
  constructor
  · intro k l e i h b₀
    obtain ⟨a,b,c,d⟩ := e.after fk v' h
    change ((Γ).flags k).1 ≠ ((Γ).axes i).val at b₀
    refine ⟨c,?_⟩
    rw [local_step (show k < (Γ).count by omega) h,ite_eq_right b₀,skip a b.le d]
  intro k b₀
  have r : k < (Γ).count := b₀
  exact (in_range fk rfl (Ends.all v') (by omega) (Nat.zero_le _) (by omega)).active

structure Engine (n d N H Q : ℕ) [NeZero n] (κ : Replace.Packet F)
    (μ : Fin n → Prop) (m : Mem Bool) : Prop extends Widths n d N H κ where
  bits : ∀ i : Fin n, m i.val = true ↔ μ i
  depth : ∀ i : Fin n,
    #((range κ.1).filter fun k => Reel.flagged κ μ k ∧ i ∈ Old.area n κ k) ≤ H
  ordered : Orderly n κ
  proper : ∀ {k}, k < κ.1 → Proper n d κ k
  sight : ∃ v, Window n κ v
  cap : ∃ α Z, (∀ i : Fin n, μ i → i ∈ Z) ∧ Limited (orderTag n κ) α Z (Q:ℤ)

theorem Given.engine (h : Given n d N H Q κ μ m) : Engine n d N H Q κ μ m := by
  obtain ⟨α,π,p,s,T,E,Z,a,b,c,d,e⟩ := h.witness
  refine ⟨h.toWidths,h.bits,h.depth,Reel.orderly a.taped b,?_,⟨_,window a b⟩,α,Z,d,e⟩
  exact fun {k} k₀ => from_taped a.taped (Nat.zero_le k) (by rwa [zero_add,← b]) c

end NR15.Spur

