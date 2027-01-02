import NR15.Root.MdCycleEstimate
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


abbrev RecordWire (F : Type) := LogWire F × Ids × Ids

namespace RecordWire
variable (z : RecordWire F)
def point (j : ℕ) : LeafWire F := (z.1.2.1,z.1.2.2.1,z.2.2,LogWire.get z.1 j)
def work (j : ℕ) : ℝ := bill z.2.2 (LogWire.get z.1 j)
def value (j : ℕ) := leaf z.1.2.1 z.1.2.2.1 z.2.2 (LogWire.get z.1 j)
def table : Mem (Leaf F) := Ledger.index z.2.1 (Ledger.empty F) (value z)
theorem single (d : ι → RecordWire F × ℕ) :
    Paid F d (fun i => value (d i).1 (d i).2)
      (fun i => work (d i).1 (d i).2) := by
  have h : Fixed F (fun r : RecordWire F × ℕ => point r.1 r.2) := by
    let c := Fixed.var (F:=F) (X:=RecordWire F × ℕ)
    let j := c.fst.fst.snd.fst.get c.snd
    let a := c.fst.fst.snd.snd.snd.snd.snd.snd.get j
    exact c.fst.fst.snd.fst.pair (c.fst.fst.snd.snd.fst.pair (c.fst.snd.snd.pair a))
  have g : Budget (fun i => work (d i).1 (d i).2) := fun _ => bill_one _ _
  exact (h.paid d g).seq (pay_leaf _)

theorem paid (d : ι → RecordWire F) (h : Budget Λ)
    (t : ∀ i, (∑ j ∈ range (d i).2.1.1, work (d i) ((d i).2.1.2 j)) ≤ Λ i) :
    Paid F d (fun i => table (d i)) Λ := by
  let b := Fixed.var (F:=F) (X:=RecordWire F)
  exact pay_steps (w:=d) (U:=fun i j => work (d i) j) (v:=value)
    h b.snd.fst fixed_empty (fun _ _ _ => bill_one _ _) t (single _)
end RecordWire
end NR53.Wedge.Spin.Deferred.Nested.Cycle
