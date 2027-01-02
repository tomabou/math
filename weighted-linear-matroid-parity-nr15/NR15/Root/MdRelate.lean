import NR15.Root.MdLocalBook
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

theorem pairs_inside (h : β.Pairs f) (v : ∀ i ∈ β.zone, ∀ j ∈ β.zone, f i j → f' i j) :
    β.Pairs f' := by
  induction β with
  | void => trivial
  | pair i j => exact v i (.inl rfl) j (.inr rfl) h
  | merge _ _ a b => exact ⟨a h.1 (fun i s j t => v i (.inl s) j (.inl t)),
      b h.2 (fun i s j t => v i (.inr s) j (.inr t))⟩
  | stretchBy _ _ u => exact u h v

theorem retag (p : History f k c ρ π χ E η δ)
    (v : ∀ i ∈ c.hidden, ∀ j ∈ c.hidden, f i j → f' i j) :
    History f' k c ρ π χ E η δ := by
  induction p with
  | base q => exact .base q
  | atop s t p h o a z d ih =>
    have m := z.below s.zone h
    refine .atop s (fun g => pairs_inside (t g) ?_) p h o a z
      (ih (fun i b j c => v i (m b) j (m c)))
    intro i b j c
    exact v i ((h.hidden _).mpr ⟨g,(s.zone g) ▸ b⟩) j ((h.hidden _).mpr ⟨g,(s.zone g) ▸ c⟩)

structure MatchingParent (P₀ : Parent F V n k f) (P₁ : Parent F V n k f') : Prop where
  base : P₀.base = P₁.base
  active : P₀.ops = P₁.ops
  hold : P₀.hold = P₁.hold
  bill : P₀.bill = P₁.bill
  floor : P₀.floor = P₁.floor
  stream : P₀.stream = P₁.stream

theorem fixed_origin (u : FixedOn P₀.base e) : ∀ i ∈ P₀.origin.hidden, e i = i := by
  intro i h
  obtain ⟨g,b⟩ := (P₀.cover.part i).mp h
  exact u g i ((P₀.data.zone g) ▸ (P₀.pieces g).hidden_subset b)

theorem renumber (u : FixedOn P₀.base e) (v : f' = pairs e f) :
    ∃ P₁ : Parent F V n k f', MatchingParent P₀ P₁ := by
  subst f'
  have t : ∀ g, (P₀.pieces g).full.Pairs (pairs e f) := by
    intro g
    refine pairs_inside (P₀.pairs g) ?_
    intro i s j t y
    rw [pairs,u g i ((P₀.data.zone g) ▸ s),u g j ((P₀.data.zone g) ▸ t)]
    exact y
  have p : History (pairs e f) k P₀.origin P₀.axis P₀.fees P₀.base.side P₀.hold
      P₀.floor P₀.bill := by
    refine retag P₀.past ?_
    intro i s j t y
    rw [pairs,fixed_origin u i s,fixed_origin u j t]
    exact y
  exact ⟨⟨_,_,_,_,_,_,_,_,_,_,_,P₀.data,t,P₀.order,P₀.all,P₀.cover,p⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

namespace MatchingParent
variable (u₃ : MatchingParent P₀ P₁)
include u₃

theorem now (q : P₀.now c ρ π χ d₁ j₀ D) : P₁.now c ρ π χ d₁ j₀ D := by
  rw [Parent.now,← u₃.base]
  exact q

theorem op (D : V → Act F n) : P₁.op D = P₀.op D := by
  rw [Parent.op,← u₃.hold,← u₃.active,← u₃.base,← u₃.stream]
  rfl

theorem charge (c : Upper (Fin n)) (π : Fin n → ℤ) : P₁.charge c π = P₀.charge c π := by
  rw [Parent.charge,← u₃.floor]
  rfl

theorem due (D : V → Act F n) : P₁.due D = P₀.due D := by
  rw [Parent.due,← u₃.bill,← u₃.base]
  rfl
end MatchingParent
end NR53.Wedge.Spin.Deferred.Nested.Cycle
