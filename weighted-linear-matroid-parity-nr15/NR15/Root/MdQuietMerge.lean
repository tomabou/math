import NR15.Root.MdUnmarked
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {lₗ : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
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
  {A : Mat F r p} {w₀ : Fin p → ℤ} {L : Prices r h}


open Replace.Adaptive
open scoped Classical
variable {Δ : Finset (Fin n)} {y : Ext F (Fin n → F)}


variable {n₀ : Notice F} {x₁ : Agenda.Files} {base : V → ℕ} {ω κ : Replace.Packet F}
  {f j : Mem Bool} {σ : Fin n → Bool} {c₀ c₁ : Call F} {x' y' : Grid F}
  {u : ℕ} {Z₀ : List (Fin n)} {H₀ : Form F (Fin n → F)}



open NR15.Root.Weave NR53.Phys NR53.Repair.Actual
variable {s₁ s₀ s' : Fin n → Bool} {g₁ : V} {o : ℕ}


variable [NeZero n] {ν : Replace.Packet F} {x : Grid F}
open Agenda Pack

open NR15.Laurel NR15.Root.Migrate
variable {src dst low : Refill.File F} {t l : ℕ}


local notation "emb" => (Function.Embedding.refl (Fin n))
local notation "scriptW" => sessionAt n₀ n c₀ c₁ x' y'

open NR15 NR15.Root.Slice NR15.Root.Tidy NR15.Cedar Cut Circuit
variable {N₂ H₂ b₀ : ℕ} {u₂ : Mem Bool}
  {D₂ : Postorder.Split.Table} {p₀ : Mem ℕ}
local notation "newFee" => twist Y (blend emb c π₀ π)
local notation "change₁" => (fun i : Fin n => i ∈ Δ)
local notation "gsrc" => replica n π κ
local notation "glow" => replica n π₀ ω
local notation "gdst" => replica n (newFee) ν
local notation "s₀'" => NR15.Root.Slice.sort N₂ H₂ b₀
local notation "old₁" => (fun k => ¬heavy n κ f (s₀') k)
local notation "old₂" => unmarked n ω (change₁) j N₂ H₂ b₀
local notation "new₁" => unmarked n ν (change₁) u₂ N₂ H₂ b₀
local notation "coeff" => Filtered.chain


def quietOp (κ : Replace.Packet F) (b : Mem Bool) (N H a : ℕ) (μ : Fin n → Prop) :=
  (Filtered.chain (Reel.step n κ) (unmarked n κ μ b N H a) κ.1)⁻¹

def smallOp (κ : Replace.Packet F) (b : Mem Bool) (N H a : ℕ) (n : ℕ) [NeZero n] :=
  (Filtered.chain (Reel.step n κ) (fun k => ¬heavy n κ b (NR15.Root.Slice.sort N H a) k) κ.1)⁻¹

structure Reassembled (n N H a : ℕ) [NeZero n]
    (κ ω ν : Replace.Packet F) (f j u₂ : Mem Bool) (μ : Fin n → Prop) : Prop where
  clear : smallOp κ f N H a n = quietOp κ f N H a μ
  product : quietOp ν u₂ N H a μ = quietOp ω j N H a μ * smallOp κ f N H a n
  early : ∀ t < ν.1, unmarked n ν μ u₂ N H a t →
    Pine.Earlier n ν (Old.area n ν t) ν.1

theorem calibrated_file (v : Upper.Kept (orderTag n κ).Known true 0 c ρ π τ χ Q A₀)
    (q : κ.1 = c.nodes) (r : NR15.Root.Weave.Rated n κ c.zone π) :
    NR15.Root.Migrate.Complete n (replica n π κ) :=
  NR15.Root.Migrate.complete v q (fun i _ => dite_eq_left i.isLt)
    (r _ rfl (fun i _ => dite_eq_left i.isLt))

theorem reassembled
    (v : Detailed n₀ x₁ f j emb B B.axis (skeleton Γ)
      base κ ω (↑Δ) c D ρ π H u σ π₀ U l₀ Z₀ H₀ c₀ c₁ x' y')
    (w : Colors n₀ x₁ f j B D base Γ κ ω ν Δ s' c ρ π π₀ H u σ)
    (zd : ν = n₀.script.refreshed n (simulate n₀.script.1 n₀.choices c₀ c₁ x' y'))
    (sc : NR15.Root.Migrate.Complete n (gsrc))
    (lc : NR15.Root.Migrate.Complete n (glow))
    (dc : NR15.Root.Migrate.Complete n (gdst))
    (h : ∀ g, Confined (U g) (B.area g))
    (y : ∀ i, i ∈ Y ↔ i ∈ Δ)
    (s : Canopy.Sorted n κ) (l : Canopy.Sorted n ω)
    (depth : Deep (Cut.big (s₀') (Bands.colors n f)) c)
    (bits : Bands.colors n u₂ = s')
    (raw₀ : NR15.Root.Slice.Raw n s' ν D₂ p₀) :
    Reassembled n N₂ H₂ b₀ κ ω ν f j u₂ (change₁) := by
  have dd (i : Fin n) : (scriptW).charge 0 i = (gdst).table.2 i.val := by
    rw [show (gdst).table.2 i.val = (newFee) i from dite_eq_left i.isLt,
      v.start (Λ:=Set.univ) i trivial]
    simp only [twist,y,mem_coe]
  have top := upper_aligned (src:=gsrc) (low:=glow) (dst:=gdst) (π:=π) (π₀:=π₀) v w zd dd sc dc h (fun i => dite_eq_left i.isLt)
  have bottom := bottom_aligned (src:=gsrc) (low:=glow) (dst:=gdst) (π:=π) (π₀:=π₀) v w zd dd lc dc (fun i => dite_eq_left i.isLt)
  refine ⟨?_,?_,fun t b d => Colors.early (src:=gsrc) (low:=glow) (dst:=gdst) w depth bits sc lc dc s l b d⟩
  · apply congrArg Inv.inv
    apply Filtered.same
    intro k b
    refine ⟨fun x => ⟨x,?_⟩,fun x => x.1⟩
    rintro ⟨i,e,z⟩
    have op := Colors.open_of_small (src:=gsrc) (low:=glow) (dst:=gdst) w depth b x
    exact Set.disjoint_left.mp op.2 e (w.source _ z)
  have eq := Colors.unmarked_chain (src:=gsrc) (low:=glow) (dst:=gdst) w depth bits raw₀ top bottom
  change coeff (Reel.step n ν) (new₁) ν.1 =
      coeff (Reel.step n κ) (old₁) κ.1 * coeff (Reel.step n ω) (old₂) ω.1 at eq
  rw [quietOp,quietOp,smallOp,eq,Matrix.mul_inv_rev]

end NR53.Wedge.Spin.Deferred.Nested
