import NR15.Root.MdLocal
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


namespace Same
variable (v₁ : Same B B')
include v₁

theorem sign (g : V) (u : Tones r₁ (B.area g) (switch (B.axis g) B.side)) :
    Tones r₁ (B'.area g) (switch (B'.axis g) B'.side) := by
  rw [← v₁.area,← v₁.axis]
  refine ⟨fun i h => ?_,u.whereRow⟩
  rw [← u.sign i h,switch,switch,v₁.side g i h]

theorem shown (g : V) (u : Shows v₀ r₁ (B.area g) v.touched (switch (B.axis g) (B.price g))
    v.map v.form) :
    Shows v₀ r₁ (B'.area g) v.touched (switch (B'.axis g) (B'.price g)) v.map v.form := by
  rw [← v₁.area,← v₁.axis]
  refine ⟨⟨u.matrix.cells,u.matrix.local_map,u.matrix.subset,?_,u.matrix.names,u.matrix.fixed,
    u.matrix.read⟩,u.used,u.block⟩
  intro i h
  rw [u.matrix.price i h,switch,switch,v₁.price g i h]

theorem stored {y : Log F} (p : Stored y emb B D k) : Stored y emb B' D k := by
  refine ⟨p.link,by rw [← v₁.axis];exact p.roots,fun g => v₁.sign g (p.sign g),?_ ,
    by rw [← v₁.axis];exact p.span,p.cap⟩
  intro g
  dsimp only
  have t := v₁.shown g (v:=D g) (p.localData g)
  rw [v₁.axis] at t
  exact t

theorem bound (p : Binder.Bound d₁ B D k) : Binder.Bound d₁ B' D k := by
  refine ⟨v₁.stored p.log,?_,?_⟩
  · rw [← v₁.axis,← v₁.area];exact p.owner
  rw [← v₁.area];exact p.mask

theorem chain (D : V → Act F n) (U : V → Op) (l : List V) :
    Ledger.chain B U D l = Ledger.chain B' U D l := by
  induction l with
  | nil => rfl
  | cons g l ih => rw [Ledger.chain,Ledger.chain,v₁.axis,ih]
end Same

def FixedOn (B : Base V n) (e : Fin n ≃ Fin n) := ∀ g, ∀ i ∈ B.area g, e i = i

theorem FixedOn.same (u : FixedOn B e) : Same (moveBase e B) B := by
  have q (g) : e ⁻¹' B.area g = B.area g := by
    ext i
    change e i ∈ B.area g ↔ _
    exact ⟨fun a => e.injective (u g _ a) ▸ a,fun a => (u g _ a).symm ▸ a⟩
  refine ⟨funext q,funext fun g => e.symm_apply_eq.mpr (u g _ (B.mem g)).symm,?_,?_⟩
  · intro g i b
    exact congrArg (B.price g) (e.injective (u g (e i) b))
  intro g i b
  exact congrArg B.side (e.injective (u g (e i) b))
end NR53.Wedge.Spin.Deferred.Nested.Cycle
