import NR15.Root.MdCycleHistory
import NR15.Root.MdCycleBinder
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


variable {f' f'' : Fin n → Fin n → Prop} {P₀ : Parent F V n k f}
    {P₁ : Parent F V n k f'} {P₂ : Parent F V n k f''} {j₀ : ℕ}

theorem Bound.now (u : Bound e P₀ P₁) (hi : Indices e z₁ w₁)
    (a : P₀.now c ρ π χ d₁ j₀ D) (z : UpperFrame e.toEmbedding c d) :
    ∃ D', P₁.now d (names e ρ) (π ∘ e) (χ ∘ e) (book n z₁ w₁ d₁) j₀ D' ∧
      ∀ g, Moved e (D g) (D' g) := by
  obtain ⟨D',q,m⟩ := path a.1 e
  refine ⟨D',?_,m⟩
  unfold Parent.now
  rw [u.base]
  exact ⟨q,sync a.2.1 z q m,hi.bound a.2.2 m⟩

theorem incl_apply (e e' : Fin n ≃ Fin n) (x : Fin n → F) :
    incl F (e'.trans e).toEmbedding x =
      incl F e.toEmbedding (incl F e'.toEmbedding x) := by
  funext i
  obtain ⟨j,rfl⟩ := (e'.trans e).surjective i
  rw [coord_eq,Equiv.trans_apply,coord_eq,coord_eq]

theorem push_apply (e e' : Fin n ≃ Fin n) (x : Ext F (Fin n → F)) :
    push (incl F (e'.trans e).toEmbedding) x =
      push (incl F e.toEmbedding) (push (incl F e'.toEmbedding) x) := by
  induction x using Wedge.induction with
  | scalar => simp
  | add _ _ h k => rw [map_add,map_add,map_add,h,k]
  | left _ _ h => rw [map_mul,map_mul,map_mul,push_gen,push_gen,push_gen,h,incl_apply]

theorem tracks_next (u : Tracks e.toEmbedding A₀ A₁) (v : Tracks e'.toEmbedding A₁ G₀) :
    Tracks (e'.trans e).toEmbedding A₀ G₀ := by
  intro x
  rw [push_apply,push_apply,u,v]

theorem tracks_id (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) :
    Tracks (Equiv.refl (Fin n)).toEmbedding A₀ A₀ := by
  let j := (Equiv.refl (Fin n)).toEmbedding
  have g (a : Fin n → F) : incl F j a = a := funext (fun i => coord_eq (Equiv.refl _) i _)
  have w (a : Ext F (Fin n → F)) : push (incl F j) a = a := by
    induction a using Wedge.induction with
    | scalar => simp
    | add _ _ h k => rw [map_add,h,k]
    | left _ _ h => rw [map_mul,push_gen,g,h]
  intro x
  rw [w,w]

theorem Bound.refl (P : Parent F V n k f) : Bound (Equiv.refl _) P P :=
  ⟨rfl,fun g => tracks_id _,tracks_id _,rfl,rfl,rfl⟩

theorem Bound.trans (p : Bound e P₀ P₁) (q : Bound e' P₁ P₂) :
    Bound (e'.trans e) P₀ P₂ := by
  refine ⟨?_,fun g => tracks_next (p.active g) (q.active g),
    tracks_next p.hold q.hold,q.bill.trans p.bill,?_,q.stream.trans p.stream⟩
  · rw [q.base,p.base];rfl
  rw [q.floor,p.floor];rfl
end NR53.Wedge.Spin.Deferred.Nested.Cycle
