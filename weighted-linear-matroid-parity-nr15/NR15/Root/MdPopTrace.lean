import NR15.Root.MdPopDisplay
import NR15.Flag.ChimeCycle
import NR15.Flag.ChimeOpen
import NR15.Flag.MZTiming
import NR15.Flag.MZArrival
import NR15.Stairs.Move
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

open NR15.Root.Solo.Relaunch NR53.Repair.Actual.Middle.Veil.Prefixes
open NR15.Flag.Lookahead
variable {X Y₀ : Selection p} {side₀ : EntryData F} {start₀ now₀ : Mem Bool} {t₁ L₁ L₂ : ℕ}

local notation "ax₀" => NR15.Marks.axes (Branched.layout task) X J
local notation "sel" => J ∆ Nested.project (Branched.layout task) z.shape Y
local notation "res" => (y₀).result book₀


open NR15.Stairs

variable {hp₀ : Pitch} {D₀ : NR53.Postorder.Split.Table} {p₀ : Mem ℕ}
  {born old₀ : Part F n} {R₀ T₀ : ℕ}


namespace Flight

variable (v : Flight g z e D₀ p₀)
include v

theorem ride (a₀ : g.Valid) (a₁ : z.Valid) :
    Travel hp₀ e g z 0 0 := by
  unfold Travel
  rw [v.owner,v.tilt]
  exact v.trace.passage _ _ _ _ v.shape a₀.tape.clean.build.separate a₁.tape.clean.build.separate

theorem count : lights z.bits = lights g.bits := by
  rw [v.tilt]
  exact Fintype.card_congr (e.subtypeEquiv (p:=fun i => (g.bits ∘ e) i = true)
    (q:=fun i => g.bits i = true) (fun _ => Iff.rfl))

local notation "moved₀" => NR15.Marks.axes (Branched.layout (shift e task)) X J

theorem low_account (ht : Bands.colors n g.lit = g.bits)
    (ht' : Bands.colors n z.lit = z.bits)
    (c : Tidy.LowInvoice n g.chart (· ∈ (ax₀)) L₁ N H a g.lit) :
    Tidy.LowInvoice n z.chart (· ∈ (moved₀)) L₁ N H a z.lit := by
  rw [NR15.Marks.axes_shift]
  exact v.trace.low_invoice (lit':=z.lit) (by rw [ht,ht',v.tilt]) c

theorem account (c : Tidy.Invoice n g.chart (· ∈ (ax₀)) L₁) :
    Tidy.Invoice n z.chart (· ∈ (moved₀)) L₁ := by
  rw [NR15.Marks.axes_shift]
  exact v.trace.invoice c

end Flight

theorem Shown.closed_travel
    (ans : Shown P₀ D j₀ g f z base log stub mask Δ x' y' Y)
    (hot : Stowed g hp₀.N hp₀.H hp₀.a hp₀.b M₀)
    (cold : Reserve P₀ base stub hp₀.N hp₀.H hp₀.a hp₀.b M₀ f active flags)
    (st : P₀.now g.shape g.owner g.fees (signs g.bits) log j₀ D)
    (chime : Chime.Link hp₀.N hp₀.H f born old₀ (Chime.credit P₀ base f hp₀.N hp₀.H))
    (fixed : Nested.Cycle.FixedOn P₀.base e)
    (trip : Travel hp₀ e born g R₀ T₀) :
    Travel hp₀ e old₀ z 0 T₀ :=
  chime.close_at (Chime.pop ans hot cold st) trip fixed cold.sites st

end NR15.Root.Cargo
