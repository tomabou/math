import NR15.Root.MdCycleGrid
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


abbrev LogWire (F : Type) := ℕ × Mem ℕ × Mem ℕ × Log F

namespace LogWire
variable (r : LogWire F)
def list := image r.2.2.1 r.2.2.2.list
def rows := image r.2.2.1 r.2.2.2.pigment.2
def get (j : ℕ) := r.2.2.2.leaf (r.2.1 j)
def charge (j : ℕ) := bill r.rows (r.get j)
def work := ∑ k ∈ range r.list.1, r.charge (r.list.2 k)
def encode := log r.1 r.2.1 r.2.2.1 r.2.2.2
end LogWire

theorem Indices.work {y : Log F} (hi : Indices e z₁ w₁) (p : Stored y emb B D k) :
    LogWire.work (n,z₁,w₁,y) ≤ allowance n k := by
  let o : Ledger.Order F :=
    ((y,((n,0),y.route.2)),(fun _ => 0),0,(fun _ => false),(fun _ _ => 0))
  have t : o.work ≤ allowance n k := Stored.total (o:=o) p
  apply le_trans _ t
  apply le_of_eq
  refine sum_congr rfl ?_
  intro j h
  have b : j < y.list.1 := mem_range.mp h
  have s : z₁ ((image w₁ y.list).2 j) = y.list.2 j := by
    obtain ⟨f,a⟩ := p.roots
    rw [image_at _ _ _ b,← a ⟨j,b⟩,hi.back,hi.direct,e.apply_symm_apply]
  change bill (image w₁ y.pigment.2) (y.leaf (z₁ ((image w₁ y.list).2 j))) = _
  rw [s]
  rfl

structure Cost (x : LogWire F) (c : ℝ) : Prop where
  len : (x.1:ℝ) ≤ c
  roots : (x.list.1:ℝ) ≤ c
  shade : (x.rows.1:ℝ) ≤ c
  all : x.work ≤ c

theorem Indices.cost {y : Log F} (hi : Indices e z₁ w₁) (p : Stored y emb B D k) :
    Cost (n,z₁,w₁,y) (allowance n k) := by
  refine ⟨width_le ..,?_,?_,hi.work p⟩
  · have : y.list.1 = Fintype.card V := p.roots.count
    exact (Nat.cast_le.mpr (this.trans_le B.bound)).trans (width_le ..)
  · apply le_trans (Nat.cast_le.mpr p.cap)
    unfold allowance
    exact (show (k:ℝ) ≤ 2*k+1 by linarith).trans
      (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (by positivity)))

end NR53.Wedge.Spin.Deferred.Nested.Cycle
