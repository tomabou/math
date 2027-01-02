import NR15.Root.MdCap
import NR53.WideLabUpperHidden
import NR53.WideLabTrialUnique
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


theorem everywhere (e : Fin n ≃ Fin n) (X : Set (Fin n)) :
    X ⊆ Set.range e.toEmbedding :=
  fun i _ => ⟨e.symm i,e.apply_symm_apply i⟩

theorem frame (e : Fin n ≃ Fin n) (c : Upper (Fin n)) :
    ∃ d, UpperFrame e.toEmbedding c d := by
  induction c with
  | real β =>
    obtain ⟨_,q⟩ := shape_exists (α:=β) (everywhere e _)
    exact ⟨_,.real q⟩
  | cut l β =>
    obtain ⟨_,q⟩ := shape_exists (α:=β) (everywhere e _)
    exact ⟨_,.cut l q⟩
  | merge _ _ a b =>
    obtain ⟨_,q⟩ := a
    obtain ⟨_,r⟩ := b
    exact ⟨_,.merge q r⟩
  | rise l _ a =>
    obtain ⟨_,q⟩ := a
    exact ⟨_,.rise l q⟩

theorem frame_eq (u : UpperFrame e.toEmbedding c d)
    (v : UpperFrame e.toEmbedding c a₁) : d = a₁ := by
  induction u generalizing a₁ with
  | real q => cases v with | real h => rw [q.same h]
  | cut l q => cases v with | cut _ h => rw [q.same h]
  | merge _ _ a b => cases v with | merge h k => rw [a h,b k]
  | rise l _ a => cases v with | rise _ h => rw [a h]

theorem inverse (u : Crop.Frame e.toEmbedding β β') :
    Crop.Frame e.symm.toEmbedding β' β := by
  induction u with
  | void => exact .void
  | pair i j =>
    simpa only [Equiv.toEmbedding_apply,Equiv.symm_apply_apply] using
      Crop.Frame.pair (e:=e.symm.toEmbedding) (e i) (e j)
  | merge _ _ a b => exact .merge a b
  | raise l _ a => exact .raise l a

theorem backward (u : UpperFrame e.toEmbedding c d) :
    UpperFrame e.symm.toEmbedding d c := by
  induction u with
  | real a => exact .real (inverse a)
  | cut l a => exact .cut l (inverse a)
  | merge _ _ a b => exact .merge a b
  | rise l _ a => exact .rise l a

theorem compose (u : Crop.Frame e.toEmbedding β β') {γ : Spin.Structure (Fin n)}
    (v : Crop.Frame e'.toEmbedding β' γ) :
    Crop.Frame (e'.trans e).toEmbedding β γ := by
  induction v generalizing β with
  | void => cases u; exact .void
  | pair i j => cases u; exact .pair _ _
  | merge _ _ a b => cases u with | merge h k => exact .merge (a h) (b k)
  | raise l _ a => cases u with | raise _ h => exact .raise _ (a h)

theorem next (u : UpperFrame e.toEmbedding c d)
    (v : UpperFrame e'.toEmbedding d a₁) : UpperFrame (e'.trans e).toEmbedding c a₁ := by
  induction v generalizing c with
  | real q => cases u with | real h => exact .real (compose h q)
  | cut l q => cases u with | cut _ h => exact .cut l (compose h q)
  | merge _ _ a b => cases u with | merge h k => exact .merge (a h) (b k)
  | rise l _ a => cases u with | rise _ h => exact .rise l (a h)

theorem covering (z : Covers Γ c) (m : ∀ g, UpperFrame e.toEmbedding (Γ g) (Γ' g))
    (u : UpperFrame e.toEmbedding c d) : Covers Γ' d := by
  refine ⟨?_,fun i => u.hidden.trans ((z.part (e i)).trans
    (exists_congr (fun g => (m g).hidden.symm)))⟩
  intro l β'
  constructor
  · intro q
    obtain ⟨β,h,v⟩ := preserve_site (backward u) q
    obtain ⟨g,w⟩ := (z.site _ _).mp h
    obtain ⟨γ,t,a⟩ := preserve_site (m g) w
    rw [(inverse v).same a]
    exact ⟨g,t⟩
  rintro ⟨g,q⟩
  obtain ⟨β,h,v⟩ := preserve_site (backward (m g)) q
  obtain ⟨γ,t,a⟩ := preserve_site u ((z.site _ _).mpr ⟨g,h⟩)
  rw [(inverse v).same a]
  exact t

end NR53.Wedge.Spin.Deferred.Nested.Cycle
