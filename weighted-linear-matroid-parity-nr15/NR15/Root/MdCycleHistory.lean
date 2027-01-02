import NR15.Root.MdCycleSync
import NR15.Root.MdCycleSaved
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


set_option maxHeartbeats 1600000 in
theorem history (b : History f k c ρ π χ E η δ) (q : UpperFrame e.toEmbedding c d) :
    ∃ E', Tracks e.toEmbedding E E' ∧
      History (pairs e f) k d (names e ρ) (π ∘ e) (χ ∘ e) E' (η ∘ e) δ := by
  induction b generalizing d with
  | base w => exact ⟨_,fun _ => rfl,.base (vacant q w)⟩
  | @atop V ev dec c z k δ E ρ θ π₀ π χ η B Γ U D O l₀ s pa h w ord all cover _ ih =>
    obtain ⟨z',c₀⟩ := frame e z
    obtain ⟨E',v,prev⟩ := ih c₀
    obtain ⟨Γ',U',O',g,x,_,t⟩ := saved s e
    obtain ⟨D',p,m⟩ := path h e
    have e₀ := History.atop t (related g pa) p (sync w q p m) ord all (covering cover g c₀) prev
    rw [blend q,show Ledger.amounts (moveBase e B) D' = Ledger.amounts B D from
      funext (amount_eq m)] at e₀
    exact ⟨_,v.chain (chain_eq m x _),e₀⟩

variable {f' : Fin n → Fin n → Prop}
structure Bound (e : Fin n ≃ Fin n) (p : Parent F V n k f) (p' : Parent F V n k f') : Prop where
  base : p'.base = moveBase e p.base
  active : ∀ g, Tracks e.toEmbedding (p.ops g) (p'.ops g)
  hold : Tracks e.toEmbedding p.hold p'.hold
  bill : p'.bill = p.bill
  floor : p'.floor = p.floor ∘ e
  stream : p'.stream = p.stream

theorem parent (p : Parent F V n k f) (e : Fin n ≃ Fin n) :
    ∃ p' : Parent F V n k (pairs e f), Bound e p p' := by
  obtain ⟨z',c₀⟩ := frame e p.origin
  obtain ⟨E',v,prev⟩ := history p.past c₀
  obtain ⟨Γ',U',O',g,x,_,t⟩ := saved p.data e
  refine ⟨⟨_,_,_,_,_,_,p.stream,_,_,_,_,t,related g p.pairs,p.order,p.all,
    covering p.cover g c₀,prev⟩,rfl,x,v,rfl,rfl,rfl⟩

namespace Bound
variable {p : Parent F V n k f} {p' : Parent F V n k f'} (b : Bound e p p')
include b

theorem op (m : ∀ g, Moved e (D g) (D' g)) :
    Tracks e.toEmbedding (p.op D) (p'.op D') := by
  rw [Parent.op,Parent.op,b.base,b.stream]
  exact b.hold.chain (chain_eq m b.active _)

theorem due (m : ∀ g, Moved e (D g) (D' g)) : p'.due D' = p.due D := by
  rw [Parent.due,Parent.due,b.base,b.bill]
  exact congrArg (p.bill + ·) (sum_congr rfl (fun g _ => amount_eq m g))

theorem charge (u : UpperFrame e.toEmbedding c d) :
    p'.charge d (π ∘ e) = p.charge c π ∘ e := by
  rw [Parent.charge,b.floor,blend u]
  rfl

end Bound
end NR53.Wedge.Spin.Deferred.Nested.Cycle
