import NR15.Root.MdCup
import NR15.Root.MdWorld
import NR15.Root.MdCarried
import NR15.Sparse.Done
import NR53.WideLabPullAll
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Returning

open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F

variable {O : V → FamilyOut F (Fin n)} {k : ℕ} {δ : ℤ} {η : Fin n → ℤ}
  {f : Fin n → Fin n → Prop} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r p h : ℕ} {J V₀ : Selection p} {S S' : Selection r} {a : Layout p S n} 
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}


open Replace.Adaptive
open scoped Classical
variable {Δ : Finset (Fin n)} {y : Ext F (Fin n → F)}


variable {n₀ : Notice F} {x₁ : Agenda.Files} {base : V → ℕ} {ω κ : Replace.Packet F}
  {f j : Mem Bool} {σ : Fin n → Bool} {c₀ c₁ : Call F} {x' y' : Grid F}
  {u : ℕ} {Z₀ : List (Fin n)} {H₀ : Form F (Fin n → F)}


open NR15.Root.Mid NR53.Branched.UpperFile Circuit
open Phys.Reader.Collect.Balance
open Postorder.Split
variable {r₁ r₂ : Fin n → Fin n} {b : Folio F} {i₀ : Refill.Repoint.Input}
  {board old : Flip.Board F} {M₁ N₁ : Mem (Front.Pile F)}
  {rol : ℕ → Grid F → Grid F} {s₀ : Fin n → Bool}

local notation "emb" => (Function.Embedding.refl (Fin n))
open Elim Crop Circuit NR53.Repair.Actual.Retie
variable {C P₀ : Matrix (Fin n) (Fin n) F} {T₀ : (Fin n → F) →ₗ[F] (Fin n → F)} {d₀ : Desk F}


def graft (n q : ℕ) (rows slab : Grid F) : Grid F :=
  rectangle q (Ledger.span n) fun i j => if j < n then slab j i else rows i j

def dense (P₀ : Matrix (Fin n) (Fin n) F) (rows : Grid F) : Grid F :=
  fun i k => if h : i < n then P₀ ⟨i,h⟩ ⬝ᵥ (fun t => rows k t.val) else 0

def nominal (d₀ : Desk F) (P₀ : Matrix (Fin n) (Fin n) F) (q : ℕ) (rows : Grid F) :=
  let G := Pull.before d₀ q rows
  graft n q G (dense P₀ G)

theorem graft_ok {i q : ℕ} {rows : Grid F} {r₁ : Module.Dual F (Fin (Ledger.span n) → F)}
    (hi : i < q) (z : Pull.Represents rows i r₁) :
    Pull.Represents (graft n q rows (dense (dual T₀) rows)) i
      (r₁.comp (Circuit.extend (original n) T₀)) := by
  intro j
  rw [graft, rectangle_in _ hi j.isLt,LinearMap.comp_apply]
  by_cases h : j.val < n
  · let k : Fin n := ⟨j.val,h⟩
    have e : j = original n k := Fin.ext rfl
    rw [if_pos h,dense,dif_pos h]
    change (dual T₀ k) ⬝ᵥ _ = _
    conv_rhs => rw [e,← incl_axis,extend_on,← z.dot,incl_dot]
    exact dotProduct_comm _ _
  · have f : j ∉ Set.range (original n) := by
      rintro ⟨k,rfl⟩
      exact h k.isLt
    rw [if_neg h, extend_out f]
    exact z j

theorem rolled (h : Closing d₀ emb B D k σ H)
    (t : CutList l₀) (v : Saved B θ π₀ Γ U O) (w : Frozen B U C T₀) :
    Rolled (nominal d₀ (dual T₀)) emb B U D l₀ := by
  intro q rows i hi f y
  have z := graft_ok (T₀:=T₀) hi (Pull.before_ok h t y hi)
  rw [← v.effective t w] at z
  exact z


end NR53.Wedge.Spin.Deferred.Nested.Returning
