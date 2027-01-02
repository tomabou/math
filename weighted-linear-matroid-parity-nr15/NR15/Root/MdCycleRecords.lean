import NR15.Root.MdCycleIndexed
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


theorem pay_log (d : ι → LogWire F) (h : Budget Λ) (t : ∀ i, Cost (d i) (Λ i)) :
    Paid F d (fun i => (d i).encode) Λ := by
  let r := Fixed.var (F:=F) (X:=LogWire F)
  let a := Fixed.var (F:=F) (X:=LogWire F × ℕ)
  have id₀ := r.fst.payTab (.num 0) a.snd d h (fun i => (t i).len)
  have col := r.fst.payTab (.bit false)
    (a.fst.snd.snd.snd.snd.fst.fst.get (a.fst.snd.fst.get a.snd)) d h (fun i => (t i).len)
  have rows := pay_image r.snd.snd.fst r.snd.snd.snd.snd.fst.snd d h (fun i => (t i).shade)
  have lis := pay_image r.snd.snd.fst r.snd.snd.snd.snd.snd.fst d h (fun i => (t i).roots)
  let Z := LogWire F × Ids × Ids
  let f := fun i => (d i,(d i).list,(d i).rows)
  have v : Paid F d f Λ := Paid.input.pair (lis.pair rows)
  have u := RecordWire.paid (F:=F) f h (fun i => (t i).all)
  exact (Paid.input.fst.pair (id₀.pair id₀)).pair
    ((col.pair rows).pair (lis.pair (v.seq u)))
end NR53.Wedge.Spin.Deferred.Nested.Cycle
