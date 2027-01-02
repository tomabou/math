import NR15.Root.MdFolioMatrices
import NR15.Root.MdFolioMatch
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


/-- Input to a pop once the selector has returned its mask. -/
abbrev Reopen (F : Type) := (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (Scroller F × Scroller F) ×
  (Binder F × TagBase F) × Mem Bool

def unwrap (n N H a b M : ℕ) (g f : Scroller F) (log : Binder F)
    (stub : TagBase F) (mask : Mem Bool) : Reopen F :=
  ((n,N,H,a,b,M),(g,f),(log,stub),mask)

namespace Reopen
variable (y : Reopen F)
abbrev wide := y.1.1
abbrev total := y.1.2.1
abbrev high := y.1.2.2.1
abbrev low := y.1.2.2.2.1
abbrev cutoff := y.1.2.2.2.2.1
abbrev side := y.1.2.2.2.2.2
abbrev live := y.2.1.1
abbrev held := y.2.1.2
abbrev book := y.2.2.1.1
abbrev patch := y.2.2.1.2
abbrev chosen := y.2.2.2

def file := dossier y.wide y.live.1 y.held.1 y.book y.patch y.chosen
def top := Pivot.textBook y.live
def bottom := Pivot.textBook y.held
def call := Returning.launch y.total y.high y.low y.cutoff y.side y.file
  y.top y.bottom y.held.2.1 y.held.2.2
def trials := y.file.probes y.top y.bottom
def tags := withdrawn y.file.desk y.chosen
def board := leader y.wide y.total y.high y.low y.cutoff y.side y.live y.held y.book y.chosen
def qAbove := highQuery y.wide y.total y.high y.low y.live y.held y.chosen y.tags y.board
def qBelow := lowQuery y.wide y.total y.high y.low y.held y.chosen

def firstCall : Call F :=
  let r := y.file.desk.log.route
  ((Ledger.span y.wide,recoverIndex r.1 r.2.2,r.2.1),y.tags,y.qAbove,Returning.close y.call)
def secondCall : Call F :=
  ((y.wide,identities y.wide,identities y.wide),y.chosen,y.qBelow,y.trials.2)
def plan := y.file.notice.script
def answer := invoke y.plan.1 y.file.notice.choices y.firstCall y.secondCall
def target := repoint y.wide y.live y.held y.chosen
def updated := Ledger.checkout y.file.desk y.board y.chosen
def reserve := prune y.target y.updated true
def shelf := Mid.renewed y.target y.updated y.plan (y.plan.unpack y.answer)
def primer := Pivot.primer y.shelf y.plan.cuts (y.plan.addresses y.answer)
def points := (Pivot.report y.primer).2
def table := Tidy.sweep y.wide y.total y.high y.low y.shelf.old y.points.1 y.points.2
  y.shelf.board.2.1 y.chosen false y.shelf.board.2.2
def output := (wheel y.shelf y.table y.points.1 y.points.2,y.reserve)
end Reopen


theorem checkout_bits {v₀ v₁ : Ledger.Desk F} {b₀ b₁ : Flip.Board F}
    {A₁ B₁ : Matrix (Fin n) (Fin n) F} {q₀ : Refill.Repoint.Input}
    (u : Flip.Encodes (prune q₀ (Ledger.checkout v₀ b₀ mask) false) A₁ s)
    (v : Flip.Encodes (prune q₀ (Ledger.checkout v₁ b₁ mask) false) B₁ s) :
    (Ledger.checkout v₀ b₀ mask).2.1 = (Ledger.checkout v₁ b₁ mask).2.1 := by
  funext i
  by_cases h : i < n
  · exact (u.color ⟨i,h⟩).trans (v.color ⟨i,h⟩).symm
  have a : currentWidth (v₀,Flip.run (Ledger.request v₀ b₀ mask)) = n := u.size
  have b : currentWidth (v₁,Flip.run (Ledger.request v₁ b₁ mask)) = n := v.size
  simp only [Ledger.checkout,Ledger.trimmed,Circuit.paint,a,b,tab_out _ _ (not_lt.mp h)]

end NR15.Root.Cargo
