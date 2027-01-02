import NR15.Root.MdCycleLayout
import NR15.Root.MdDomain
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

open NR15.Flag.Macro.Migrate (shift)
variable {S₃ : Selection r} {sub : S ⊆ S₃} {q₀ : Reprice.Task (Ordinary.Name p S₃) n}
  {p₃ : Parent F V n k (mates (Branched.layout q₀))}
  {p₄ : Parent F V n k (mates (Branched.layout (shift e q₀)))}
  {s : Fin n → Bool}
local notation "unit₀" => Branched.Layout.restrict (Branched.layout q₀) sub
local notation "unit₁" => Branched.Layout.restrict (Branched.layout (shift e q₀)) sub

open NR15.Root.Solo
theorem seats [NeZero n] (u : Seats q₀ S c s) (z : UpperFrame e.toEmbedding c d) :
    Seats (shift e q₀) S d (s ∘ e) := by
  refine ⟨u.sub,Set.ext ?_,fun j => ?_,fun j => ?_⟩
  · intro i
    have w : i ∈ d.zone ↔ e i ∈ c.zone := z.full.mem
    rw [w,u.cover]
    exact exists_congr fun k => (e.symm_apply_eq).symm
  · change s (e (e.symm (q₀.fst (.inr j)))) = true ↔ _
    rw [e.apply_symm_apply,u.color]
  change s (e (e.symm (q₀.snd (.inr j)))) = false
  rw [e.apply_symm_apply,u.blank]

theorem scene [NeZero n] (v : Scene A w₀ L J (unit₀) c ρ π τ χ Q A₀ M E η)
    (b : Upper.Build true d (names e ρ) (π ∘ e) (τ ∘ e) (χ ∘ e) Q' A₁)
    (z : UpperFrame e.toEmbedding c d) (g : Tracks e.toEmbedding A₀ A₁)
    (w : Tracks e.toEmbedding E E') :
    Scene A w₀ L J (unit₁) d (names e ρ) (π ∘ e) (τ ∘ e) (χ ∘ e) Q' A₁
      (M.pull (incl₀)) E' (η ∘ e) := by
  have t : Space (Branched.layout q₀) c := ⟨v.space.cover,v.space.pairs⟩
  exact ⟨(NR15.Flag.Macro.Migrate.space z t).restrict sub,b,fun _ => v.odd _,
    z.uniform v.uniform,Crop.legal e.toEmbedding v.legal,fun i h => v.outside _ (mt z.full.mem.mpr h),
    rates v.prices,represents v.real g w⟩

variable {z₁ w₁ : Mem ℕ} {j₀ : ℕ} {d₁ : Binder F}

theorem rebuild [NeZero n] (hi : Indices e z₁ w₁)
    (b : Upper.Build true d (names e ρ) (π ∘ e) (τ ∘ e) (χ ∘ e) Q' A₁)
    (z : UpperFrame e.toEmbedding c d) (g : Tracks e.toEmbedding A₀ A₁)
    (u : p₃.now c ρ π χ d₁ j₀ D)
    (v : Scene A w₀ L J (unit₀) c ρ π τ χ Q A₀ M (p₃.op D) (p₃.charge c π)) :
    ∃ (p₄ : Parent F V n k (mates (Branched.layout (shift e q₀)))), ∃ D',
      Bound e p₃ p₄ ∧ p₄.now d (names e ρ) (π ∘ e) (χ ∘ e) (book n z₁ w₁ d₁) j₀ D' ∧
      Scene A w₀ L J (unit₁) d (names e ρ) (π ∘ e) (τ ∘ e) (χ ∘ e) Q' A₁
        (M.pull (incl₀)) (p₄.op D') (p₄.charge d (π ∘ e)) := by
  obtain ⟨p₄,m⟩ := manager p₃ e
  obtain ⟨D',h,t⟩ := m.now hi u z
  refine ⟨p₄,D',m,h,?_⟩
  rw [m.charge z]
  exact scene v b z g (m.op t)
end NR53.Wedge.Spin.Deferred.Nested.Cycle
