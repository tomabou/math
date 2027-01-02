import NR15.Root.MdPopInvoice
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


open NR53.Wedge.Spin.Deferred.Ledger.Masks
open NR53.Front.Pile NR53.Phys.Reader.Collect.Balance


set_option quotPrecheck false
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

local notation "x₀" => dossier n g.z f.z log stub mask
local notation "raw₀" => (x₀).raw.plan.1
local notation "probe₀" => ((x₀).probes g.piles f.piles).1
local notation "call₀" => Returning.launch N H a b M₀ (x₀) g.piles f.piles f.cuts f.index
local notation "y₀" => unwrap n N H a b M₀ g.actual f.actual log stub mask
local notation "tag₀" => withdrawn (g.desk log) mask
local notation "fbGraph" => graph P₀ D g log
local notation "rol₀" => extendBy f g log
local notation "o₀" => cash (x₀).desk (fbGraph) (x₀).mask
local notation "upperCall" => (x₀).main g.piles f.piles (o₀) (rol₀)
local notation "lowerCall" => (x₀).ordinary g.piles f.piles f.z.board
local notation "out₀" => after P₀ D g f log stub mask
local notation "key₀" => keys (x₀) g.piles f.piles f.z.board (fbGraph) (rol₀)
local notation "scr" => (x₀).notice.script
local notation "slab" => Pivot.primer z.z (scr).cuts ((scr).addresses (key₀))
local notation "target₀" => repoint n g.actual f.actual mask
local notation "head₀" => leader n N H a b M₀ g.actual f.actual log mask
local notation "check₀" => Ledger.checkout (g.desk log) (head₀) mask

open NR15.Flag.StaticCost

variable {B₀ j₁ J₀ : ℕ} {fee : ℝ}

open NR53.Repair.Actual.Middle.Veil.Prefixes
variable {side₀ : EntryData F} {D₀ : NR53.Postorder.Split.Table} {p₀ : Mem ℕ}
  {grid : Grid F} {ν₀ : Fin n → Prop} {b₂ len : ℕ}


theorem OpenFrame.billed (v : OpenFrame g d₀ N H a b M)
    (a₀ : inside old P₀.base)
    (p₀ : Config task A w L P₃ D J S log j₀ g)
    (u : Nested.Cycle.Bound e P₀ P₃) (hi : Indices e q q₁)
    (shape : NR15.Flag.StaticCost.Shape N H M)
    (dt : 0 < δ) (ambient : r ≤ N)
    (up : M ≤ M₀) (bump : j₀ ≤ 10*(H*H)) :
    Shipment.Charge (packBack n d₀ N H a b M old q q₁ g.actual log r side₀) δ
      (opening δ N H M₀ j₁ B₀ len) := by
  have z : envelope δ N H M B₀ len ≤ opening δ N H M₀ j₁ B₀ len :=
    (envelope_mono dt up le_rfl le_rfl).trans (opening_more dt)
  have w₀ : n ≤ N := by have := v.room;omega
  exact opened_charge a₀ v p₀ u hi
    ((shape.bounds dt).budget.trans ((shape.envelope_base dt).trans z))
    ((shape.envelope_migrate dt).trans z) ambient
    ((shape.envelope_ledger dt w₀ bump).trans z)

local notation "pkt" => dispatchAt n d₀ N H a b M₀ (carrier z grid D₀ p₀) log r side₀ mask

theorem Offer.billed (v : Offer task side₀ N H a b M₀ k₂ z grid D₀ p₀ mask ν₀)
    (cfg : Config task A w L P₃ D J S log j₀ z)
    (tax : (4*a+14)*k₂ ≤ H*q₀)
    (tally : Slice.Depth n z.chart (Weave.marked N H b₂ z.bits z.chart) t ∨ H*H ≤ t)
    (scale : NR15.Flag.Macro.Scale n d₀ p N H M a b₂ t)
    (count : lights z.bits = d₀) (ambient : r ≤ N)
    (shape : NR15.Flag.StaticCost.Shape N H M₀)
    (dt : 0 < δ) (w₀ : n ≤ N) (bump : j₀ ≤ 10*(H*H)) :
    Dispatch.Charge (pkt) δ (opening δ N H M₀ j₁ B₀ len) := by
  have u : envelope δ N H M₀ B₀ len ≤ opening δ N H M₀ j₁ B₀ len := opening_more dt
  exact v.charge cfg tax tally scale count ambient
    ((shape.bounds dt).budget.trans ((shape.envelope_base dt).trans u))
    ((shape.envelope_migrate dt).trans u)
    ((shape.envelope_ledger dt w₀ bump).trans u)

end NR15.Root.Cargo
