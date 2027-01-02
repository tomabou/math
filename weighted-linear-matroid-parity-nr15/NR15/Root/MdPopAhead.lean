import NR15.Root.MdPopFlight
import NR15.Root.MdPopDisplay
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


namespace Pop
variable {o : Pop F} {D₀ : NR53.Postorder.Split.Table} {p₀ : Mem ℕ} {grid : Grid F}

structure Ahead (o : Pop F) (n p r d N H a b M : ℕ) [NeZero n]
    (g f : Part F n) (log book : Binder F) (side : EntryData F) (stub : TagBase F)
    (active : Mem Bool) (flags : Mem ℕ) : Prop where
  dim : o.dim = n
  pairs : o.pairs = p
  rank : o.rank = r
  lights : o.lights = d
  total : o.total = N
  high : o.high = H
  low : o.low = a
  cutoff : o.cutoff = b
  side₀ : o.side = M
  mix : o.mixed = g.actual
  cold : o.cold = f.actual
  funds : o.log = log
  book₀ : o.book₀ = book
  labels : o.labels = side
  patch : o.patch = stub
  active₀ : o.active = active
  flags₀ : o.flags = flags

namespace Ahead
variable (s₀ : Ahead o n p r d₀ N H a b M₀ g f log book₀ side₀ stub active flags)
include s₀
local notation "mask₀" => maskAt solver N H a b M₀ g f log active flags
local notation "request₀" => chooseAt N H a b M₀ g.actual f.actual log active flags
local notation "signals" => widened n p side₀.1 o.start o.now mask
local notation "cargo₀" => carrier z grid D₀ p₀
local notation "ship" => dispatchAt n d₀ N H a b M₀ (cargo₀) (res).2 r side₀ (signals)


theorem draft_eq : o.draft = (request₀) := by
  rw [draft,s₀.total,s₀.high,s₀.low,s₀.cutoff,s₀.side₀,s₀.mix,s₀.cold,s₀.funds,s₀.active₀,s₀.flags₀]

theorem chosen_eq (solve : NR53.Recovery.Book.Solver F) :
    o.chosen solve = maskAt solve N H a b M₀ g f log active flags := by
  rw [Pop.chosen,s₀.draft_eq,Chooser.mark,maskAt]
  apply congrArg (Thaw.Fast.expose solve)
  rfl

variable (hm : mask = maskAt solver N H a b M₀ g f log active flags)
include hm

theorem reveal_eq : o.reveal solver = (y₀) := by
  rw [reveal,s₀.dim,s₀.total,s₀.high,s₀.low,s₀.cutoff,s₀.side₀,s₀.mix,s₀.cold,s₀.funds,
    s₀.patch,s₀.chosen_eq,← hm]

theorem result_eq : o.shown solver = (res) := by
  rw [shown,s₀.reveal_eq hm,s₀.book₀]

theorem signal_eq : o.signal solver = (signals) := by
  rw [signal,s₀.dim,s₀.pairs,s₀.labels,s₀.chosen_eq,← hm]

theorem send_eq (e : (res).1 = (cargo₀)) : o.send solver = (ship) := by
  rw [send,s₀.dim,s₀.lights,s₀.total,s₀.high,s₀.low,s₀.cutoff,s₀.side₀,s₀.rank,
    s₀.labels,s₀.signal_eq hm,s₀.result_eq hm,e]

theorem next_eq (e : (res).1 = (cargo₀)) : o.next solver =
    NR15.Marks.replace p side₀.1 o.now mask z.z.cut := by
  rw [Pop.next,s₀.pairs,s₀.labels,s₀.chosen_eq,← hm,s₀.result_eq hm,e]
  rfl

end Ahead
end Pop
end NR15.Root.Cargo
