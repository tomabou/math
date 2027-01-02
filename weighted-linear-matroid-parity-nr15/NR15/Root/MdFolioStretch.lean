import NR15.Root.MdFolioRecord
import NR15.Root.MdStowedFlow
import NR15.Root.MdStowed
import NR15.Root.MdCycleTones
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Cargo
open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR53.Postorder.Split
open NR53.Front (Pile)
open Finset Matrix Module Skew NR15.Root.Mid NR15.Root.Weave NR15.Root.Pivot
open NR15.Root.Rank NR15.Root.Slice NR15.Root.Needles
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Phys.Reader.Collect.Balance NR53.Repair.Actual.Forest
open NR53.Postorder.Split.Pages.Compressed NR15.Run
open scoped Classical symmDiff

variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {I : Type} [Fintype I] [DecidableEq I] {N H a b M m t u k : ℕ}
  {r p h : ℕ} {J : Selection p} {S S₀ : Selection r}
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}
  {ι : Type*} {T : ι → ℝ} {δ : ℝ}
variable {B : Base I n} {D : I → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ : Fin n → ℤ}
  {Γ : I → Upper (Fin n)} {U : I → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {O : I → FamilyOut F (Fin n)} {l₀ : List I} {base : I → ℕ} {s σ : Fin n → Bool}
  {d c : Upper (Fin n)} {Q : FamilyOut F (Fin n)}
  {W K G : Form F (Fin n → F)} {ν : Replace.Packet F}
  {A₀ E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Y : List (Fin n)} {Δ : Finset (Fin n)}
local notation "emb" => Function.Embedding.refl (Fin n)

variable {g f : Part F n} {x : Folio F}

open NR15.Flag.Macro.Migrate NR53.Wedge.Spin.Crop
variable {e : Fin n ≃ Fin n} {z₁ : Shelf F} {p₁ : Mem ℕ} {r₁ : Fin n → Fin n}
  {m₀ m₁ : Mem ℕ} {y₁ : Grid F} 


variable {d₀ : ℕ} {q q₁ : Mem ℕ}
open NR15.Cedar
open NR15.Flag.Macro NR15.Flag.Macro.Migrate
open NR53.Branched.Rescan.Period
open NR53.Wedge.Spin.Deferred.Nested.Cycle
variable {e' : Fin n ≃ Fin n} {rel₀ rel₁ : Fin n → Fin n → Prop}
  {P₀ : Parent F I n k rel₀} {P₁ : Parent F I n k rel₁}
  {j₀ : ℕ} {log : Binder F} {old : Mem Bool}
open NR15.Root.Solo
variable {task t₀ : Reprice.Task (Ordinary.Name p S₀) n}
  {P₃ : Parent F I n k (mates (Branched.layout task))}
  {P₄ : Parent F I n k (mates (Branched.layout t₀))}
  {D₁ : I → Act F n}
variable {stub : TagBase F} {mask : Mem Bool} {M₀ M₁ : ℕ}

open NR53.Recovery.Mid.Fir
variable {active : Mem Bool} {flags : Mem ℕ}

open NR15.Root.Court NR15.Root.Tidy NR15.Root.Thin
variable {S₁ : Set I} {y : Ext F (Fin n → F)}

open NR53.Recovery.Mid.Fir.Fast NR53.Substitute NR53.Substitute.Pool
variable {solver : NR53.Recovery.Book.Solver F} {C : ℕ}

open NR53.Wedge.Spin.Deferred.Circuit
open NR53.Elim
variable {pin : Fin n → Fin n}
local notation "χ₀" => signs g.bits

open NR53.Repair.Actual.Retie

open NR53.Wedge.Spin.Deferred.Nested.Returning
variable {x' y' : Grid F} {q₀ : ℕ}
attribute [local instance] nonempty_world

variable {I₀ : Type} [Fintype I₀] [DecidableEq I₀] {k₁ m₂ : ℕ}
  {R₁ : Parent F I₀ n k₁ rel₁} {D₂ : I₀ → Act F n} {book₀ : Binder F}
  {moved : Upper (Fin n)} {leg : Branched.Layout p S n}
  {η : Fin n → ℤ} {echo : Flip.Board F} {z : Part F n}

open NR53.Branched.Reduce
open NR15.Tier.Track
variable {gate gate₀ : Set (Fin n) → Prop} {Λ Ξ : Set (Fin n)}

variable {r₀ k₂ : ℕ}

namespace Shown
variable (ans : Shown P₀ D j₀ g f z base log stub mask Δ x' y' Y)
  (cold : Reserve P₀ base stub N H a b M₀ f active flags)
  (hot : Stowed g N H a b M₀)
  (claim : Claim P₀ D base g f mask Δ)
include ans

set_option quotPrecheck false

local notation "x₀" => dossier n g.z f.z log stub mask
local notation "fbGraph" => graph P₀ D g log
local notation "rol₀" => extendBy f g log
local notation "o₀" => cash (x₀).desk (fbGraph) (x₀).mask
local notation "i₀" => repoint n g.actual f.actual mask
local notation "upperCall" => (x₀).main g.piles f.piles (o₀) (rol₀)
local notation "lowerCall" => (x₀).ordinary g.piles f.piles f.z.board
local notation "fee₀" => blend emb g.shape P₀.fees g.fees
local notation "tone₀" => palette n g.lit
local notation "hue₀" => blend emb g.shape P₀.base.side (signs g.bits)
local notation "out₀" => imprint (x₀) g.piles f.piles f.z.board (fbGraph) (rol₀) (i₀)
local notation "key₀" => keys (x₀) g.piles f.piles f.z.board (fbGraph) (rol₀)


theorem stain (price : f.fees = P₀.fees) :
    Colors (x₀).notice (x₀).orders (x₀).lit (x₀).cold P₀.base D base P₀.pieces
      (x₀).upper (x₀).tape z.chart Δ z.bits g.shape g.owner g.fees f.fees
        g.medium j₀ g.bits := by
  rw [price]
  exact ans.colors

include hot in
theorem lit : lights z.bits = lights g.bits := by
  have w := ans.colors.lit
  change _ = lights (Bands.colors n g.lit) at w
  rw [hot.tint] at w
  exact w

include hot cold claim

theorem bill : Rank.Together n N H (b+1) M₀ (x₀) g.piles f.piles :=
  hot.together cold.ready (x:=x₀) ⟨rfl,rfl,rfl,rfl⟩ (ans.stain cold.price) claim.taskMask

theorem plans :
    (x₀).raw.plan.1 ≤ 64*n ∧ (x₀).raw.plan.1 + 1 ≤ H*H - lights z.bits :=
  hot.amounts cold.ready (x:=x₀) ⟨rfl,rfl,rfl,rfl⟩ (ans.stain cold.price) claim.taskMask

local notation "scr" => (x₀).notice.script
local notation "slab" => Pivot.primer z.z (scr).cuts ((scr).addresses (key₀))

theorem flex (wide : 2 ≤ n) (room : 10*n ≤ N)
    (h₀ : Slice.Depth n g.chart (Weave.marked N H b g.bits g.chart) t)
    (h₁ : Slice.Depth n f.chart (Weave.marked N H b f.bits f.chart) k₂)
    (mt : t+k₂ ≤ m*m) (lim : Tilt.Limit n N H a b m) :
    Tilt.Flex n N H a b m z.shape z.owner z.bits z.chart (scr).cuts
      ((scr).addresses (key₀)) z.lit := by
  apply hot.reachable cold.ready (x:=x₀) ⟨rfl,rfl,rfl,rfl⟩ (ans.stain cold.price)
    claim.taskMask wide room ans.covered cold.covers P₀.data.zone (Y:=Y) _ ans.sizes
    ans.shown rfl h₀ h₁ mt lim
  rw [cold.owner]
  exact ans.change

theorem travel (wide : 2 ≤ n) (room : 10*n ≤ N)
    (h₀ : Slice.Depth n g.chart (Weave.marked N H b g.bits g.chart) t)
    (h₁ : Slice.Depth n f.chart (Weave.marked N H b f.bits f.chart) k₂)
    (mt : t+k₂ ≤ m*m) (lim : Tilt.Limit n N H a b m) :
    Tilt.Enabled (slab) N H b m ∧
    Tilt.Travel n N H a b m z.shape z.owner z.fees z.bits z.chart
      (Pivot.report (slab)).2.1 (Pivot.report (slab)).2.2 z.lit := by
  have q := ans.flex cold hot claim wide room h₀ h₁ mt lim
  exact ⟨q.enabled ans.built,q.travel ans.built ans.shown.rate⟩

theorem flex_or (wide : 2 ≤ n) (room : 10*n ≤ N)
    (h₀ : m = H ∨ ∃ t k, Slice.Depth n g.chart (Weave.marked N H b g.bits g.chart) t ∧
      Slice.Depth n f.chart (Weave.marked N H b f.bits f.chart) k ∧ t+k ≤ m*m) (lim : Tilt.Limit n N H a b m) :
    Tilt.Flex n N H a b m z.shape z.owner z.bits z.chart (scr).cuts
      ((scr).addresses (key₀)) z.lit := by
  apply hot.reachable_or cold.ready (x:=x₀) ⟨rfl,rfl,rfl,rfl⟩ (ans.stain cold.price)
    claim.taskMask wide room ans.covered cold.covers P₀.data.zone (Y:=Y) _ ans.sizes
    ans.shown rfl h₀ lim
  rw [cold.owner]
  exact ans.change

theorem travel_or (wide : 2 ≤ n) (room : 10*n ≤ N)
    (h₀ : m = H ∨ ∃ t k, Slice.Depth n g.chart (Weave.marked N H b g.bits g.chart) t ∧
      Slice.Depth n f.chart (Weave.marked N H b f.bits f.chart) k ∧ t+k ≤ m*m) (lim : Tilt.Limit n N H a b m) :
    Tilt.Enabled (slab) N H b m ∧
    Tilt.Travel n N H a b m z.shape z.owner z.fees z.bits z.chart
      (Pivot.report (slab)).2.1 (Pivot.report (slab)).2.2 z.lit := by
  have q := ans.flex_or cold hot claim wide room h₀ lim
  exact ⟨q.enabled ans.built,q.travel ans.built ans.shown.rate⟩

end Shown
end NR15.Root.Cargo
