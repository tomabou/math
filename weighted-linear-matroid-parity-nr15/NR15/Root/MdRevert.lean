import NR15.Root.MdRelate
import NR15.Root.MdFixed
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

namespace Bound
variable (u₃ : Bound e P₀ P₁) (h₀ : FixedOn P₀.base e)
include u₃ h₀

theorem same : Same P₁.base P₀.base := by
  rw [u₃.base]
  exact h₀.same

theorem reverted (v : P₁.now c ρ π χ d₁ j₀ D) : P₀.now c ρ π χ d₁ j₀ D := by
  have a := u₃.same h₀
  exact ⟨a.path v.1,a.sync v.1 v.2.1,a.bound v.2.2⟩

theorem equal_ops : P₀.ops = P₁.ops := by
  funext g
  have v := P₀.data.off g
  exact fixed_point (h₀ g) v.remote v.inside (u₃.active g)

theorem equal_hold : P₀.hold = P₁.hold :=
  fixed_point (fixed_origin h₀) (history_remote P₀.past) P₀.past.axes u₃.hold

theorem equal_op (D : V → Act F n) : P₁.op D = P₀.op D := by
  rw [Parent.op,Parent.op,← u₃.equal_hold h₀,← u₃.equal_ops h₀,
    (u₃.same h₀).chain,u₃.stream]

theorem equal_due (v : P₁.now c ρ π χ d₁ j₀ D) : P₁.due D = P₀.due D := by
  rw [Parent.due,Parent.due,u₃.bill]
  exact congrArg (P₀.bill + ·) (sum_congr rfl (fun g _ => (u₃.same h₀).gap_eq v.1 g))

theorem equal_charge (v : P₁.now c ρ π χ d₁ j₀ D) : P₁.charge c π = P₀.charge c π := by
  have t := (u₃.reverted h₀ v).2.1
  funext i
  rw [Parent.charge,Parent.charge,u₃.floor]
  by_cases b : i ∈ c.hidden
  · obtain ⟨g,s⟩ := (t.hidden i).mp b
    rw [blend_hidden b,blend_hidden b,Function.Embedding.refl_apply,Function.comp_apply,h₀ g i s]
  rw [blend_ordinary b,blend_ordinary b]

theorem observed (v : P₁.now c ρ π χ d₁ j₀ D)
    (s : Scene A w₀ L J a c ρ π τ χ Q A₀ M (P₁.op D) (P₁.charge c π)) :
    P₀.now c ρ π χ d₁ j₀ D ∧
    Scene A w₀ L J a c ρ π τ χ Q A₀ M (P₀.op D) (P₀.charge c π) ∧
    P₁.due D = P₀.due D := by
  rw [u₃.equal_op h₀,u₃.equal_charge h₀ v] at s
  exact ⟨u₃.reverted h₀ v,s,u₃.equal_due h₀ v⟩
end Bound
end NR53.Wedge.Spin.Deferred.Nested.Cycle
