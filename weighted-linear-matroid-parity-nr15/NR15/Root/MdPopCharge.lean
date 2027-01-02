import NR15.Root.MdPopBills
import NR15.Root.MdPopAhead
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

open NR15.Root.Solo.Relaunch NR53.Repair.Actual.Middle.Veil.Prefixes
open NR15.Flag.Lookahead
variable {X Y₀ : Selection p} {side₀ : EntryData F} {start₀ now₀ : Mem Bool} {t₁ L₁ L₂ : ℕ}

local notation "ax₀" => NR15.Marks.axes (Branched.layout task) X J
local notation "sel" => J ∆ Nested.project (Branched.layout task) z.shape Y
local notation "res" => (y₀).result book₀


local notation "mask₀" => maskAt solver N H a b M₀ g f log active flags
local notation "request₀" => chooseAt N H a b M₀ g.actual f.actual log active flags
local notation "tax₀" => opening δ N H M₀ j₁ B₀ Δ.card
local notation "reopen₀" => reopen H a Δ.card
local notation "width₀" => breadth H M₀ B₀ Δ.card

variable {o : Pop F} {D₀ : NR53.Postorder.Split.Table} {p₀ : Mem ℕ} {grid : Grid F}


namespace Pop.Ahead
variable (s₀ : Ahead o n p r d₀ N H a b M₀ g f log book₀ side₀ stub active flags)
  (hm : mask = maskAt solver N H a b M₀ g f log active flags)
include s₀ hm

local notation "signals" => widened n p side₀.1 o.start o.now mask
local notation "cargo₀" => carrier z grid D₀ p₀
local notation "ship" => dispatchAt n d₀ N H a b M₀ (cargo₀) (res).2 r side₀ (signals)

theorem charge (e : (res).1 = (cargo₀)) (p₁ : p ≤ n) (n₀ : n ≤ N)
    (back : Shipment.Charge o.trip δ fee)
    (v : Reopen.Fare δ n N H a M₀ j₁ q₀ Δ.card (Fintype.card I) J₀ M₀ fee)
    (q : Chooser.Charge (request₀) δ solver C fee)
    (z₀ : Reopen.Deposited (y₀) j₁ q₀ (Δ.card+2*Fintype.card I) J₀ M₀ δ fee)
    (due : Reopen.Due (y₀) book₀ fee)
    (w : Dispatch.Charge (ship) δ fee) :
    Charge o δ solver C fee := by
  refine ⟨v.budget,?_,?_,back,?_,?_,?_,?_⟩
  · rw [s₀.dim]
    exact v.width (by omega)
  · rw [s₀.pairs]
    exact v.width (by omega)
  · rw [s₀.draft_eq]
    exact q
  · rw [s₀.reveal_eq hm,s₀.side₀]
    exact ⟨_,_,_,_,z₀⟩
  · rw [s₀.reveal_eq hm,s₀.book₀]
    exact due
  rw [s₀.send_eq hm e]
  exact w

theorem mark (e : (res).1 = (cargo₀))
    (ans : Shown P₀ D j₀ g f z base log stub mask Δ x' y' Y)
    (claim : Claim P₀ D base g f mask Δ) (giv : Given task side₀ g)
    (mk : oldMark p o.now = J) :
    oldMark p (o.next solver) = (sel) := by
  rw [s₀.next_eq hm e]
  exact ans.selection claim giv mk

end Pop.Ahead
end NR15.Root.Cargo
