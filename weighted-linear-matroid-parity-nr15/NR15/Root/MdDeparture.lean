import NR15.Root.MdDispatch
import NR15.Root.MdFolioEntry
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


open NR53.Repair.Actual.Middle.Veil.Prefixes
variable {D₀ : NR53.Postorder.Split.Table} {p₀ : Mem ℕ}
    {side₀ : EntryData F} {grid : Grid F} {ν₀ : Fin n → Prop}


set_option quotPrecheck false
set_option maxRecDepth 4096
set_option maxHeartbeats 2300000

abbrev Platform (F : Type) := NR15.Flag.Macro.Migrate.Output F × EntryData F

namespace Platform
variable (u : Platform F)
abbrev tape := u.1.1
abbrev preview := u.1.2.1
abbrev side := u.2
abbrev address := u.side.1
abbrev signs₁ := u.side.2.1
abbrev labels := u.side.2.2.1
abbrev marks := u.side.2.2.2
end Platform


structure Landed (task : Reprice.Task (Ordinary.Name p S₀) n) (sub : S ⊆ S₀)
    (d N H M a b t k₂ q₀ : ℕ) (ν : Fin n → Prop) (u : Platform F) (z : Part F n) : Prop where
  grant : NR15.Flag.Macro.Grant task sub d N H M a b t k₂ q₀ ν u.marks z.z u.preview z.grid
    z.cuts z.index u.address u.signs₁ u.labels z.shape z.root z.owner z.fees z.endFee z.offer z.op z.edge
  check : z.bits = rowBits n d
  actual : z.actual = u.tape

def Part.preparedAt (z : Part F n) (grid : Grid F) (D₀ : Postorder.Split.Table) (p₀ : Mem ℕ) :=
  {z with grid := grid, cuts := D₀, index := p₀}

structure Flight (z z' : Part F n) (e : Fin n ≃ Fin n) (D₀ : Postorder.Split.Table)
    (p₀ : Mem ℕ) : Prop where
  trace : NR15.Flag.Macro.Migrate.Trace n z.bits z.chart z'.chart e D₀ p₀ z'.index
  shape : UpperFrame e.toEmbedding z.shape z'.shape
  tracks : Tracks e.toEmbedding z.op z'.op
  project : Projects e.toEmbedding z.offer z'.offer
  tilt : z'.bits = z.bits ∘ e
  owner : z'.owner = turn e z.owner
  base : z'.root = turn e z.root
  fee : z'.fees = z.fees ∘ e
  last : z'.endFee = z.endFee ∘ e
  edge : z'.edge = z.edge.pull (incl F e.toEmbedding)

theorem black_indices (n : ℕ) (lit : Mem Bool) :
    Indices (ordered n lit) (black n lit).2.1 (black n lit).2.2 :=
  ⟨(black_code n lit).direct,(black_code n lit).back⟩

variable {b₂ : ℕ}
local notation "x₀" => carrier z grid D₀ p₀
local notation "bank" => black n z.lit
local notation "perm" => ordered n z.lit
local notation "pkt" => dispatchAt n d₀ N H a b m (x₀) log r side₀ mask
namespace Offer
variable (v : Offer task side₀ N H a b m k₂ z grid D₀ p₀ mask ν₀)
    (cfg : Config task A w L P₃ D J S log j₀ z)
    (fee : (4*a+14)*k₂ ≤ H*q₀)
    (tally : Slice.Depth n z.chart (Weave.marked N H b₂ z.bits z.chart) t ∨ H*H ≤ t)
    (scale : NR15.Flag.Macro.Scale n d₀ p N H M a b₂ t)
    (count : lights z.bits = d₀) (ambient : r ≤ N)
include v cfg fee tally scale count ambient


theorem charge {R : ℝ}
    (tax : Pivot.budget δ N H m ≤ R)
    (bd : NR15.Flag.Macro.Migrate.cost N H ≤ R) (cp : Ledger.allowance n j₀ ≤ R) :
    Dispatch.Charge (pkt) δ R := by
  have ent := v.arrived fee tally scale count ambient
  have p := ((black_indices n z.lit).cost cfg.stock.2.2.log).mono cp
  exact ⟨v.filed,tax,p.len,ent.fits,bd,ambient,p⟩

end Offer
end NR15.Root.Cargo
