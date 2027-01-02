import NR15.Root.MdCycleLeaf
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


namespace Indices
variable (hi : Indices e z₁ w₁)
include hi

theorem value_at {y : Log F} (h : NR53.Names y.list (fun g => (B.axis g).val)) (g : V) :
    (log n z₁ w₁ y).leaf ((moveBase e B).axis g).val =
      leaf z₁ w₁ (image w₁ y.pigment.2) (y.leaf (B.axis g).val) := by
  have b : ∃ k < y.list.1, y.list.2 k = (e ((moveBase e B).axis g)).val := by
    obtain ⟨f,x⟩ := h
    exact ⟨_,(f.symm g).isLt,by simp [← x,moveBase]⟩
  change records z₁ w₁ y _ = _
  rw [records,written (hi.hit _ b),hi.direct]
  simp [moveBase]

theorem switched (p : Fin n → ℤ) (b : Fin n) :
    switch b p ∘ e = switch (e.symm b) (p ∘ e) := by
  simpa using switch_eq e (e.symm b) p

theorem stored {y : Log F} (p : Stored y emb B D k) (m : ∀ g, Moved e (D g) (D' g)) :
    Stored (log n z₁ w₁ y) emb (moveBase e B) D' k := by
  refine ⟨carries_id _,hi.roots p.roots,?_,?_,?_,p.cap⟩
  · intro g
    have z := hi.tones (p.sign g)
    rw [hi.switched] at z
    exact z
  · intro g
    dsimp only
    rw [hi.value_at p.roots]
    have z := hi.shows (p.localData g) (p.sign g) (m g)
    rw [hi.switched] at z
    exact z
  · intro g
    rw [hi.value_at p.roots]
    exact p.span g

theorem own (p : Binder.Bound d₁ B D k) (g : V) (i : Fin n) (b : e i ∈ B.area g) :
    Binder.item (book n z₁ w₁ d₁) i.val = ((moveBase e B).axis g).val := by
  change tab 0 n (owner n z₁ w₁ d₁) i.val = _
  rw [tab_in _ _ i.isLt,owner,hi.direct,ite_eq_left ((p.mask _).mpr ⟨g,b⟩),
    p.owner _ _ b,hi.back]
  rfl

theorem bound (p : Binder.Bound d₁ B D k) (m : ∀ g, Moved e (D g) (D' g)) :
    Binder.Bound (book n z₁ w₁ d₁) (moveBase e B) D' k := by
  refine ⟨hi.stored p.log m,hi.own p,fun i => ?_⟩
  change (decide (Binder.item (book n z₁ w₁ d₁) i.val < n) && true) = true ↔ ∃ g, e i ∈ B.area g
  simp only [Bool.and_true,decide_eq_true_eq]
  constructor
  · contrapose!
    intro h₀
    have z : ¬Binder.marked d₁ (e i).val = true := by
      rw [p.mask];exact fun ⟨g,b⟩ => h₀ g b
    change n ≤ tab 0 n (owner n z₁ w₁ d₁) i.val
    rw [tab_in _ _ i.isLt,owner,hi.direct,ite_eq_right z]
  · rintro ⟨g,b⟩
    rw [hi.own p _ _ b]
    exact Fin.isLt _

end Indices
end NR53.Wedge.Spin.Deferred.Nested.Cycle
