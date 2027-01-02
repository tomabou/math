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


theorem renamed (e : Fin n ≃ Fin n) (ρ : Fin n → Fin n) (i : Fin n) :
    e (names e ρ i) = ρ (e i) := e.apply_symm_apply _

theorem sync (h : Synced emb B D c ρ π χ)
    (z : UpperFrame e.toEmbedding c d)
    (p : Lineage (moveBase e B) D')
    (m : ∀ g, Moved e (D g) (D' g)) :
    Synced emb (moveBase e B) D' d (names e ρ) (π ∘ e) (χ ∘ e) := by
  refine ⟨fun g => (p g).proper,?_,fun i u => h.all (e i) (z.hidden.mp u)⟩
  intro g
  obtain ⟨l,β,site,t⟩ := h.hit g
  obtain ⟨γ,s,v⟩ := preserve_site z site
  have a : e ((moveBase e B).axis g) = B.axis g := e.apply_symm_apply _
  have b := (m g).pin
  refine ⟨l,γ,s,everywhere (Equiv.refl _) _,fun i => (t.zone (e i)).trans v.mem.symm,?_,?_,?_⟩
  · intro i u
    apply e.injective
    exact (renamed _ _ _).trans ((t.pin _ (v.mem.mp u)).trans b.symm)
  · intro i u
    change π (e i) = stretch (edge ((moveBase e B).axis g) (D' g).pin (B.price g ∘ e))
      (D' g).pin l i
    rw [← step_eq,Function.comp_apply,a,b]
    exact t.fee _ (v.mem.mp u)
  intro i u
  change χ (e i) = edge ((moveBase e B).axis g) (D' g).pin (B.side ∘ e) i
  rw [← edge_eq,Function.comp_apply,a,b]
  exact t.hue _ (v.mem.mp u)

theorem blend (b : UpperFrame e.toEmbedding c d) :
    Ledger.blend emb d (π₀ ∘ e) (π ∘ e) = Ledger.blend emb c π₀ π ∘ e := by
  funext i
  change (if i ∈ d.hidden then π₀ (e i) else π (e i)) =
    if e i ∈ c.hidden then π₀ (e i) else π (e i)
  simp only [b.hidden,Equiv.toEmbedding_apply]

theorem vacant (b : UpperFrame e.toEmbedding c d) (w : Entire c) : Entire d :=
  fun i v => w (e i) (b.hidden.mp v)

theorem related (a : ∀ g, UpperFrame e.toEmbedding (Γ g) (Γ' g))
    (b : ∀ g, (Γ g).full.Pairs f) :
    ∀ g, (Γ' g).full.Pairs (pairs e f) :=
  fun g => (a g).full.pairs (b g) (fun _ _ h => h)

end NR53.Wedge.Spin.Deferred.Nested.Cycle
