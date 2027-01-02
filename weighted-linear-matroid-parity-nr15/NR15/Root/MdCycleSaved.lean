import NR15.Root.MdCycleBuild
import NR15.Root.MdCycleSpace
import NR15.Root.MdCyclePath
import NR15.Root.MdCycleShape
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


def One (c : Upper (Fin n)) (θ : Fin n → Fin n) (π₀ π χ : Fin n → ℤ)
    (i : Fin n) (E : Op) (P₀ : FamilyOut F (Fin n)) : Prop :=
  ∃ (r : Bool) (Q : FamilyOut F (Fin n)) (A₀ : Op) (Z : Form F (Fin n → F)) (v : Fin n → F)
      (h : v i = 1),
    Upper.Build r c θ π₀ π χ Q A₀ ∧ Legal π χ Z ∧
    Allowed π χ i v ∧ Confined (liftAt Z i v h) c.zone ∧
    E = A₀.trans (liftAt Z i v h) ∧ P₀ = installed Q π Z i v ∧
    Realizes (stretch π i 1) χ P₀ (stars F i c.zone)

set_option maxHeartbeats 1800000 in
theorem shift_one (b : One c θ π₀ π χ i E Q)
    (odd : ∀ i, χ i % 2 = 1) (e : Fin n ≃ Fin n) :
    ∃ d E' Q', UpperFrame e.toEmbedding c d ∧ Tracks e.toEmbedding E E' ∧
      Projects e.toEmbedding Q Q' ∧
      One d (names e θ) (π₀ ∘ e) (π ∘ e) (χ ∘ e) (e.symm i) E' Q' := by
  obtain ⟨j,rfl⟩ := e.surjective i
  rw [e.symm_apply_apply]
  obtain ⟨r,P,C,Z,v,h,build,law,allow,off,rfl,rfl,stars⟩ := b
  obtain ⟨d,P',C',shape,k,b,t⟩ := remap_upper (ν:=names e θ) build (everywhere e _)
    odd (fun i _ => e.apply_symm_apply _)
  have x := travel e.toEmbedding Z j v h
  refine ⟨d,_,_,shape,t.chain x,b.next π Z j v,r,P',C',_,_,h,k,Crop.legal e.toEmbedding law,
    (fun _ y => allow _ y),confined x (fun _ => shape.full.mem) off,rfl,rfl,?_⟩
  rw [Upper.zone,← shape.full.zone]
  exact b.raise (everywhere e _) odd law allow k.good.sound (by decide) stars

theorem saved (b : Saved B θ π₀ Γ U O) (e : Fin n ≃ Fin n) :
    ∃ Γ' U' O',
      (∀ g, UpperFrame e.toEmbedding (Γ g) (Γ' g)) ∧
      (∀ g, Tracks e.toEmbedding (U g) (U' g)) ∧
      (∀ g, Projects e.toEmbedding (O g) (O' g)) ∧
      Saved (moveBase e B) (names e θ) (π₀ ∘ e) Γ' U' O' := by
  have h₀ (g) : One (Γ g) θ π₀ (B.price g) B.side (B.axis g) (U g) (O g) := b.child g
  choose a u p t x y r using fun g => shift_one (h₀ g) b.odd e
  refine ⟨a,u,p,t,x,y,fun i => b.odd _,?_,fun g => (t g).uniform (b.hue g),r⟩
  intro g
  exact Set.ext (fun i => (t g).full.mem.trans (by change e i ∈ (Γ g).zone ↔ e i ∈ B.area g; rw [b.zone]))

end NR53.Wedge.Spin.Deferred.Nested.Cycle
