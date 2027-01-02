import NR15.Roll.Bottom
import NR15.Roll.Total
import NR15.Roll.BlocksPay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Shell

open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Fold
open NR53.Phys.Reader.Collect NR53.Phys.Reader.Collect.Balance NR53.Front.Pile
open NR15.Root.Slice NR53.Branched.Reduce
local notation "pt" => NR53.Postorder.Split.cut
variable {o : ℕ}

open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested NR15.Root.Mid
variable {γ : Upper (Fin n)} {ρ : Fin n → Fin n} {χ : Fin n → Bool}

open NR53.Branched.Rescan.Period NR53.Branched.UpperFile
open NR53.Postorder.Split.Pages.LocalPath NR53.Wedge.Recover
open NR53.Wedge.Spin.Deferred.Nested.Cut
variable {x : Wave F} {V₀ : Mem (Pile F)} {Z₀ : List (Fin x.width)} {b₀ : Mem Bool}

open NR15.Root.Needles
variable {L : Hull.Layers} {M : ℕ}
local notation "χ₀" => Bands.colors n b₀
local notation "low₀" => Slice.heavy n κ b₀ (sort N H a)
local notation "high₀" => Slice.heavy n κ b₀ (sort N H b)
local notation "mid₀" => fun k => low₀ k ∧ ¬ high₀ k
local notation "zone" => Old.area n κ
local notation "sizeAt" => fun t => Finset.card (Bands.rows (χ₀) (zone t))
local notation "tip₀" => Hull.stop L
local notation "index₀" => Hull.block L

variable {V₁ : Grid F}
local notation "lit₀" => tags (scaleAt n κ b₀ D (sort N H a))
local notation "lit₁" => tags (scaleAt n κ b₀ D (sort N H b))
local notation "dusk" => overOnly (Prod.fst κ) (lit₀) (lit₁)

variable {a₀ : ι → Replace.Packet F} {f : ι → Postorder.Split.Table} {p : ι → Mem ℕ}
  {n₀ N₀ H₀ k₀ h₀ M₀ : ι → ℕ} {l₀ m₀ : ι → Mem Bool}


open NR15.Root.Carve
variable {q₁ : ℕ} {q₀ : ι → ℕ}

variable {C : Fin n → Finset ℕ}
local notation "stub" => lowPacket n N H a κ D p₀ b₀
local notation "shelf₁" => blocks n N H a b M κ D p₀ b₀ 64 q₁ V₁
local notation "allOps" => Filtered.chain (Reel.step n κ) (fun _ => True) (Prod.fst κ)


def transform (n N H a b M q : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (b₀ : Mem Bool) (V : Grid F) :=
  Scatter.applyAll n q (lowPacket n N H a κ D p₀ b₀)
    (blocks n N H a b M κ D p₀ b₀ 64 q V)

theorem direct_proper (t : Match.Straight n (χ₀) κ) : Scatter.Straight n κ :=
  fun k e => ⟨t.addr k e,t.pivot k e,t.diag k e,t.inside k e,fun _ _ => by simp⟩

namespace Permit
variable (y : Permit n N H a b M κ D p₀ b₀)
include y

theorem fence (u : Scatter.Fence κ C (M*M+1)) : Scatter.Fence (stub) C (M*M+1) := by
  have g := (y.raw.picked_low (y₀:=sort N H a) (b₀:=b₀)).partition
  intro k e
  unfold lowPacket compressed
  rw [Hull.mask e]
  exact u _ (g.bound y.raw e)

theorem sound (h : 4*a+14 ≤ H) (c : q₁ ≤ 64*n) (r : q₁ ≤ H*H)
    (u : Scatter.Fence κ C (M*M+1)) (z : Scatter.Covered C q₁ V₁) :
    Scatter.Sound n q₁ (M*M+1) (4*a+24) (stub) (shelf₁) := by
  refine ⟨inferInstance,C,direct_proper (y.low_stage h).laws,y.fence u,?_,y.low_depth⟩
  intro j e
  have p := u.chain (direct_proper y.raw.tape) (heavy n κ b₀ (sort N H a))
    le_rfl (z j e)
  intro i l
  change (shelf₁) i.val j = 0
  rw [y.blocks_ok 64 c r i j e]
  exact p i l

theorem result (h : 4*a+14 ≤ H) (c : q₁ ≤ 64*n) (r : q₁ ≤ H*H)
    (j : ℕ) (t : j < q₁) :
    column n (transform n N H a b M q₁ κ D p₀ b₀ V₁) j = (allOps) *ᵥ column n V₁ j := by
  have v : column n (shelf₁) j = restAt n κ b₀ N H a *ᵥ column n V₁ j :=
    funext fun i => y.blocks_ok 64 c r i j t
  have e := Scatter.final (direct_proper (y.low_stage h).laws) t (shelf₁)
  rw [restore_eq (a:=a) (H:=H) (N:=N) (b₀:=b₀) y.raw,← mulVec_mulVec,
    ← v,y.low_eq]
  exact e
end Permit


end NR15.Root.Shell
