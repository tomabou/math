import NR15.Root.MdFolioProof
import NR15.Root.MdFolioCharge
import NR15.Root.MdSoundFinal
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


abbrev Part.desk (g : Part F n) (log : Binder F) :=
  Binder.desk log g.z.owner g.z.board
abbrev Part.lowerDesk (g : Part F n) (log : Binder F) :=
  Binder.desk log g.z.owner g.actual.1.board

abbrev contactAt (P : Parent F I n k rel₀) (D : I → Act F n) (g : Part F n) :=
  contactForm P.base.sockets P.base P.ops D P.stream (Pad emb g.medium)

def graph (P : Parent F I n k rel₀) (D : I → Act F n) (g : Part F n) (log : Binder F) :=
  Court.ghost (contactAt P D g) (frontBoard (g.desk log)).2.1

def extendBy (f g : Part F n) (log : Binder F) := nominal (g.desk log) (dual (mat f.op))


local notation "x₀" => dossier n g.z f.z log stub mask
local notation "fbGraph" => graph P₀ D g log
local notation "rol₀" => extendBy f g log


abbrev Certified (P : Parent F I n k rel₀) (D : I → Act F n) (g f : Part F n)
    (base : I → ℕ) (stub : TagBase F) (mask : Mem Bool) (log : Binder F)
    (j₀ : ℕ) (Δ : Finset (Fin n)) (x y : Grid F) :=
  let a := dossier n g.z f.z log stub mask
  let j := graph P D g log
  Detailed a.notice a.orders a.lit a.cold emb P.base P.base.axis (skeleton P.pieces)
    base a.upper a.tape Δ g.shape D g.owner g.fees g.medium j₀ g.bits P.fees
    P.ops P.stream Δ.toList f.medium
    (a.main g.piles f.piles (cash a.desk j a.mask) (extendBy f g log))
    (a.ordinary g.piles f.piles f.z.board) x y

namespace Dormant
variable (v : Dormant P₀ base stub N H a b M₀ f active flags)
    (st : P₀.now g.shape g.owner g.fees (signs g.bits) log j₀ D)
    (vh : Stowed g N H a b M)
include v st vh

theorem graph_ok :
    Flip.Encodes (fbGraph) (Spin.physical (contactAt P₀ D g))
      (inputColor (g.desk log).screen P₀.base D) := by
  exact Court.ghost_at (b₀:=f.lit) P₀.data (listed P₀) v.frozen
    (vh.closing (f:=f) (stub:=stub) (mask:=fun _ => false) st)
    (v.tone.trans (Stowed.ready v.ready).fee)
    (by rw [v.ready.tray.tint]; exact v.ready.ok.values.graded)

theorem verify (q : Claim P₀ D base g f mask Δ) :
    ∃ x y, Certified P₀ D g f base stub mask log j₀ Δ x y := by
  have c := q.rules v.toCold st vh
  exact tight_calls (b:=x₀) c v.ready.tray.bound.sound.width vh.checked
    (Stowed.ready v.ready).checked vh.data.1 (data v.ready).1
    (v.graph_ok st vh) v.ready.ok.values
    (rolled c.close (listed P₀) P₀.data v.frozen) (listed P₀)

end Dormant
end NR15.Root.Cargo
