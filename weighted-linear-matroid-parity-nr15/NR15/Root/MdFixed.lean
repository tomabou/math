import NR15.Root.MdCycleContext
import NR15.Root.MdCover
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


theorem fixes {x : Ext F (Fin n → F)} (g : ∀ i ∈ X₀, e i = i) (b : OnAxes X₀ x) :
    push (incl₀) x = x := by
  induction b with
  | unit => rw [map_one]
  | zero => rw [map_zero]
  | add _ _ c d => rw [map_add,c,d]
  | scale m _ a => rw [map_smul,a]
  | @left x i h _ t => rw [map_mul,into,t,Equiv.toEmbedding_apply,g _ h]

theorem fixed_tracks (g : ∀ i ∈ X₀, e i = i)
    (f : Remote E X₀) (s : WithinAxes E X₀) :
    Tracks e.toEmbedding E E := by
  suffices w : E.toLinearMap.comp (push (incl₀)).toLinearMap =
      (push (incl₀)).toLinearMap.comp E.toLinearMap from fun x => LinearMap.congr_fun w x
  apply term_ext
  intro X
  change E (push (incl₀) (term F X)) = push (incl₀) (E (term F X))
  induction X using WellFounded.induction (measure (fun l : List (Fin n) => l.length)).wf with
  | h X ih =>
    by_cases k : ∀ j ∈ X, j ∈ X₀
    · have z := term_in (F:=F) k
      rw [fixes g z,fixes g (s (Set.Subset.refl _) z)]
    push Not at k
    obtain ⟨j,m,z⟩ := k
    have eq := List.perm_cons_erase m
    have l : (X.erase j).length < X.length := by
      have h := eq.length_eq
      rw [List.length_cons] at h
      omega
    have u := ih (X.erase j) l
    have off : e.toEmbedding j ∉ X₀ := by
      intro a
      exact z (e.injective (g _ a) ▸ a)
    obtain ⟨c,hc⟩ := term_perm (F:=F) eq
    rw [hc,map_smul,map_smul,map_smul,map_smul]
    congr 1
    rw [show term F (j :: X.erase j) = basisElt F j * term F (X.erase j) from rfl,
      f _ z,map_mul (push (incl₀)),map_mul (push (incl₀)),into,f _ off,u]

theorem fixed_point (g : ∀ i ∈ X₀, e i = i)
    (f : Remote E X₀) (s : WithinAxes E X₀) (q : Tracks e.toEmbedding E E') :
    E = E' := by
  apply LinearEquiv.ext
  intro x
  apply push_inj e
  exact ((fixed_tracks g f s) x).symm.trans (q x)

theorem chain_remote (v : Synced emb B D c ρ π χ)
    (u : ∀ g, Confined (U g) (B.area g)) (l : List V) :
    Remote (Ledger.chain B U D l) c.hidden := by
  induction l with
  | nil => exact fun _ _ _ => rfl
  | cons g l ih =>
    have y : B.area g ⊆ c.hidden := fun i h => (v.hidden i).mpr ⟨g,h⟩
    exact (((u g).remote.chain (v.valid g).held.remote).more y).chain ih

theorem history_remote (v : History f k c ρ π χ E η δ) : Remote E c.hidden := by
  induction v with
  | base => exact fun _ _ _ => rfl
  | atop s _ _ h _ _ z _ ih =>
    exact (ih.more (z.below s.zone h)).chain (chain_remote h s.off _)
end NR53.Wedge.Spin.Deferred.Nested.Cycle
