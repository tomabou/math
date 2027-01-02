import NR15.Root.MdQuietMerge
import NR15.Root.MdCyclePartial
import NR15.Flag.Calm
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


theorem mixed
    (v : Detailed n₀ x₁ f j emb B B.axis (skeleton Γ)
      base κ ω (↑Δ) c D ρ π H u σ π₀ U l₀ Z₀ H₀ c₀ c₁ x' y')
    (w : Colors n₀ x₁ f j B D base Γ κ ω ν Δ s' c ρ π π₀ H u σ)
    (zd : ν = n₀.script.refreshed n (simulate n₀.script.1 n₀.choices c₀ c₁ x' y'))
    (sc : NR15.Root.Migrate.Partial n (gsrc) (Colors.openSlots n (gsrc) c))
    (lc : NR15.Root.Migrate.Complete n (glow))
    (dc : NR15.Root.Migrate.Complete n (gdst))
    (h : ∀ g, Confined (U g) (B.area g))
    (y : ∀ i, i ∈ Y ↔ i ∈ Δ)
    (l : NR15.Root.Cargo.LightOrder n ω j N₂ H₂ b₀)
    (depth : Deep (Cut.big (s₀') (Bands.colors n f)) c)
    (bits : Bands.colors n u₂ = s')
    (raw₀ : NR15.Root.Slice.Raw n s' ν D₂ p₀) :
    Reassembled n N₂ H₂ b₀ κ ω ν f j u₂ (change₁) := by
  have dd (i : Fin n) : (scriptW).charge 0 i = (gdst).table.2 i.val := by
    rw [show (gdst).table.2 i.val = (newFee) i from dite_eq_left i.isLt,
      v.start (Λ:=Set.univ) i trivial]
    simp only [twist,y,mem_coe]
  have top : ∀ o ∈ Colors.openSlots n (gsrc) c,
      NR15.Root.Migrate.Aligned n (gsrc) (gdst) o (displace x₁ o) :=
    (Colors.above_link (src:=gsrc) (low:=glow) (dst:=gdst) w sc.nests).result (scripted dc zd)
      sc.law sc.nests dd sc.win (fun _ b => top_patch (src:=gsrc) (low:=glow) (dst:=gdst)
        (π:=π) (π₀:=π₀) v w zd dd b h (fun i => dite_eq_left i.isLt))
  have bottom := bottom_aligned (src:=gsrc) (low:=glow) (dst:=gdst) (π:=π) (π₀:=π₀) v w zd dd lc dc (fun i => dite_eq_left i.isLt)
  have early (t) (b : t < ν.1) (y₀ : new₁ t) :
      Pine.Earlier n ν (Old.area n ν t) ν.1 := by
    rcases Colors.located (src:=gsrc) (low:=glow) (dst:=gdst) w b with
      ⟨i,h,rfl,_⟩|⟨g,i,h,rfl,_⟩
    · exact (Colors.above_link (src:=gsrc) (low:=glow) (dst:=gdst) w sc.nests).partial_early sc dc
        (fun _ v => w.top_area v.1)
        (Colors.open_of_new (src:=gsrc) (low:=glow) (dst:=gdst) w depth bits h y₀)
    have a := (Colors.below_iff (src:=gsrc) (low:=glow) (dst:=gdst) w bits h).mpr y₀
    have j₀ := Colors.bottom_quiet (src:=gsrc) (low:=glow) (dst:=gdst) w depth bits h a
    have b₁ := Colors.below_link (src:=gsrc) (low:=glow) (dst:=gdst) w g lc.nests
    intro t₁ p₁ p₂ m₁
    exact b₁.early_at lc dc
      (fun _ v => w.belowArea
        (mem_packet.mpr ⟨v.1,v.2.1.le⟩)) j₀ (l i (b₁.first i j₀) a.1) m₁
  refine ⟨?_,?_,early⟩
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
