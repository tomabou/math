import NR53.WideLabLedgerPass

/-! The order of the cut chain is immaterial because the members have pairwise disjoint support. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
open scoped Classical
namespace Ledger
variable {F : Type} [Field F] [DecidableEq F]
  {n m : ℕ} {L S : Set (Fin n)} {p s : Fin n → ℤ} {a b i j : Fin n}
  {M : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {A Z : Form F (Fin n → F)} {G : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r t ℓ : ℕ} {l : ℤ} {u : Ids} {flags : Mem Bool}
  {Y X : Type} {J : Type*} {T : J → ℝ}
variable {d : Patch F} {y : Leaf F} {p₀ : Mem ℤ}
open Branched
variable {α : Addresses} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m} {σ : Fin m → Bool}
variable {o : Order F} {v : Log F} {w : J → Order F}
variable {V : Type} [Fintype V] {g : V} {b₀ : ℕ}
variable {B : Base V n} {D : V → Act F n} {k : ℕ}
open Crop
variable {c : Upper (Fin m)} {β : Spin.Structure (Fin m)}
  {ρ φ ψ : Fin m → Fin m} {π χ τ χ₁ : Fin m → ℤ} {H : Form F (Fin m → F)}
  {c' : Upper (Fin t)} {ρ' : Fin t → Fin t} {π' χ' : Fin t → ℤ}
variable {D' : V → Act F n} {Z₀ W : List (Fin m)}
variable {i₀ j₀ a₀ b₀ : Fin m} {d₁ : Act F n} {d₂ : Act F m}
open Wedge.Recover
variable [DecidableEq V]
variable {p₁ : ℕ} {τ₀ : Fin n → Fin p₁ → Prop} {P : V → Tagged F (Fin n) (Fin p₁)}
  {π₀ : Fin n → ℤ} {γ : V → Spin.Structure (Fin n)}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Γ : V → Spin.Structure (Fin m)}
  {U₀ : V → Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {δ₀ : V → Act F m} {j₁ : V → Fin m}
local notation "Op" => Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)
variable {r₀ : Bool} {a₁ : Upper (Fin m)} {l₀ l₁ : List V} {I₀ I₁ : Set V}
  {Q Q' : FamilyOut F (Fin m)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}

theorem Shelved.order (z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀)
    (p : l₀.Perm l₁) :
    chain z.base U₀ δ₀ l₀ = chain z.base U₀ δ₀ l₁ := by
  induction p with
  | nil => rfl
  | cons g _ ih => rw [chain,chain,ih]
  | swap i j l =>
    by_cases h : j = i
    · subst j;rfl
    have u := z.sep h
    rw [z.zone,z.zone] at u
    apply LinearEquiv.ext
    intro x
    exact congrArg (chain z.base U₀ δ₀ l)
      (z.pass j u (z.effect i).1 (z.effect i).2 x)
  | trans _ _ a b => exact a.trans b

theorem Shelved.reorder (z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀)
    (a : l₀.Nodup) (b : l₁.Nodup) (c : ∀ g, g ∈ l₀ ↔ g ∈ l₁) :
    chain z.base U₀ δ₀ l₀ = chain z.base U₀ δ₀ l₁ :=
  z.order ((List.perm_ext_iff_of_nodup a b).mpr c)

/-! Replace virtual placeholders by the actual lower structures and retain the list of leaves read. -/
section
variable {a₂ : Spin.Structure (Fin m)} {S₀ S₁ : Finset V}
  {π₁ χ₂ p₂ s₂ : Fin m → ℤ}
variable {z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀}

inductive Filled (Γ : V → Spin.Structure (Fin m)) :
    Upper (Fin m) → Spin.Structure (Fin m) → Finset V → Prop
  | real (a : Spin.Structure (Fin m)) : Filled Γ (.real a) a ∅
  | cut {l : ℤ} {β : Spin.Structure (Fin m)} {g : V} (eq : β.zone = (Γ g).zone) :
      Filled Γ (.cut l β) (.stretchBy l (Γ g)) {g}
  | merge {c d : Upper (Fin m)} {α β : Spin.Structure (Fin m)} {S T : Finset V}
      (one : Filled Γ c α S) (two : Filled Γ d β T) (sep : Disjoint S T) :
      Filled Γ (.merge c d) (.merge α β) (S ∪ T)
  | rise {l : ℤ} {c : Upper (Fin m)} {α : Spin.Structure (Fin m)} {S : Finset V}
      (child : Filled Γ c α S) : Filled Γ (.rise l c) (.stretchBy l α) S

theorem Filled.zone (u : Filled Γ c β S₀) : c.zone = β.zone := by
  induction u with
  | real => rfl
  | cut h => exact h
  | merge _ _ _ a b => exact congrArg₂ (· ∪ ·) a b
  | rise _ h => exact h

theorem Filled.subset (u : Filled Γ c β S₀) (h : g ∈ S₀) : (Γ g).zone ⊆ c.hidden := by
  induction u with
  | real => simp at h
  | cut q =>
    obtain rfl := Finset.mem_singleton.mp h
    exact q.symm.subset
  | merge _ _ _ a b =>
    exact Or.elim (Finset.mem_union.mp h)
      (fun m => Set.Subset.trans (a m) Set.subset_union_left)
      (fun m => Set.Subset.trans (b m) Set.subset_union_right)
  | rise _ a => exact a h

theorem Filled.complete (u : Filled Γ c β S₀) (v : i₀ ∈ c.hidden) :
    ∃ g ∈ S₀, i₀ ∈ (Γ g).zone := by
  induction u with
  | real => exact False.elim v
  | @cut l β g q =>
    exact ⟨g,mem_singleton_self _,q ▸ (show i₀ ∈ β.zone from v)⟩
  | merge _ _ _ a b =>
    rcases v with v|v
    · obtain ⟨g,m,w⟩ := a v
      exact ⟨g,mem_union_left _ m,w⟩
    obtain ⟨g,m,w⟩ := b v
    exact ⟨g,mem_union_right _ m,w⟩
  | rise _ a => exact a v

theorem Filled.all (u : Filled Γ c β S₀)
    (z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀)
    (h : Synced e B D c ρ π χ) : S₀ = univ := by
  apply Finset.eq_univ_of_forall
  intro g
  have v : e (j₁ g) ∈ B.area g := by rw [← z.entry];exact B.mem g
  obtain ⟨b,m,t⟩ := u.complete ((h.hidden _).mpr ⟨g,v⟩)
  rw [z.zone] at t
  exact B.eq t v ▸ m

end

end Ledger

end NR53.Wedge.Spin.Deferred
