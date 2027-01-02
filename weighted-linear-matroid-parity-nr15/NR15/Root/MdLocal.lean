import NR15.Root.MdCycleContext
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cycle
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Crop
open scoped symmDiff Classical
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B B' : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {i j a₀ b₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ Γ' : V → Upper (Fin n)} {U U' : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β β' : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F
local notation "Iso" => (Fin n → F) ≃ₗ[F] (Fin n → F)

variable {O O' : V → FamilyOut F (Fin n)} {k : ℕ} {δ : ℤ} {η : Fin n → ℤ}
  {f : Fin n → Fin n → Prop} {E E' : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r p h : ℕ} {J V₀ : Selection p} {S S' : Selection r} {a : Layout p S n} 
  {A : Mat F r p} {w₀ : Fin p → ℤ} {L : Prices r h}
  {e e' : Fin n ≃ Fin n} {v w : Act F n} {X₀ : Set (Fin n)}
local notation "emb" => (Function.Embedding.refl (Fin n))
local notation "incl₀" => (incl F e.toEmbedding)

open NR53.Branched.Rescan.Period
variable {z₁ w₁ : Mem ℕ} {u : Ids} {p₀ : Mem ℤ}
    {v₀ : Leaf F} {r₁ : Ledger.Palette} {d₁ : Binder F}
    {ι : Type*} {Λ : ι → ℝ}


theorem local_edge (b : π i = τ i) (a₀ b₀ : Fin n) :
    edge a₀ b₀ π i = edge a₀ b₀ τ i := by
  simp [edge,switch,b]

theorem local_stretch (b : π i = τ i) (a₀ b₀ : Fin n) (l : ℤ) :
    stretch (edge a₀ b₀ π) b₀ l i = stretch (edge a₀ b₀ τ) b₀ l i := by
  simp [stretch,local_edge b]

theorem scope (off : ∀ i ∉ X₀, H.val (axis F i) = 0)
    (nz : H.val (axis F i) (axis F j) ≠ 0) :
    i ∈ X₀ ∧ j ∈ X₀ := by
  constructor
  · by_contra a
    exact nz (by rw [off _ a,LinearMap.zero_apply])
  by_contra b
  exact nz (by rw [Form.skew,off _ b,LinearMap.zero_apply,neg_zero])

theorem local_exact (v : ∀ i ∈ X₀, π i = τ i) (off : ∀ i ∉ X₀, H.val (axis F i) = 0) :
    exactForm π H = exactForm τ H := by
  apply form_ext
  intro i j
  rw [exactForm,exactForm,matrix_at,matrix_at]
  by_cases g : H.val (axis F i) (axis F j) = 0
  · simp [tightMatrix,g]
  obtain ⟨a,b⟩ := scope off g
  simp [tightMatrix,v _ a,v _ b]

theorem local_path (p : Ledger.Path X₀ π χ a₀ v)
    (y : ∀ i ∈ X₀, π i = π₁ i) (z : ∀ i ∈ X₀, χ i = χ₂ i) :
    Ledger.Path X₀ π₁ χ₂ a₀ v := by
  induction p with
  | initial b => exact .initial b
  | @step u b l H _ mem pos law off ih =>
    have w : u.replace π a₀ b H = u.replace π₁ a₀ b H := by
      rw [Act.replace,Act.replace,local_exact (τ:=edge a₀ b π₁)
        (fun i k => local_edge (y i k) _ _) off]
    rw [w]
    refine .step ih mem pos ?_ off
    intro i j h
    obtain ⟨a,d⟩ := scope off h
    rw [← local_stretch (y i a),← local_stretch (y j d),← local_edge (z i a),← local_edge (z j d)]
    exact law _ _ h

structure Same (B B' : Base V n) : Prop where
  area : B.area = B'.area
  axis : B.axis = B'.axis
  price : ∀ g, ∀ i ∈ B.area g, B.price g i = B'.price g i
  side : ∀ g, ∀ i ∈ B.area g, B.side i = B'.side i

namespace Same
variable (v₁ : Same B B')
include v₁

theorem path (p : Lineage B D) : Lineage B' D := by
  intro g
  rw [← v₁.area,← v₁.axis]
  exact local_path (p g) (v₁.price g) (v₁.side g)

theorem sync (p : Lineage B D) (u : Synced emb B D c ρ π χ) :
    Synced emb B' D c ρ π χ := by
  refine ⟨fun g => ((v₁.path p) g).proper,?_,?_⟩
  · intro g
    obtain ⟨l,β,t,w⟩ := u.hit g
    refine ⟨l,β,t,everywhere (Equiv.refl _) _,by rw [← v₁.area];exact w.zone,w.pin,?_,?_⟩
    · intro i h
      rw [← v₁.axis,w.fee i h]
      exact local_stretch (v₁.price g _ ((w.zone i).mpr h)) _ _ _
    intro i h
    rw [← v₁.axis,w.hue i h]
    exact local_edge (v₁.side g _ ((w.zone i).mpr h)) _ _
  rw [← v₁.area]
  exact u.all

theorem gap_eq (p : Lineage B D) (g : V) : Ledger.amounts B D g = Ledger.amounts B' D g := by
  have m : (D g).pin ∈ B.area g := (p g).proper.held.current
  simp [Ledger.amounts,gap,switch,← v₁.axis,v₁.price _ _ (B.mem g),v₁.price _ _ m]
end Same
end NR53.Wedge.Spin.Deferred.Nested.Cycle
