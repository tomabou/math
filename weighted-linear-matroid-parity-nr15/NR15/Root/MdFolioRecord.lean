import NR15.Root.MdFolioPins
import NR15.Root.MdFolioSheet
import NR15.Root.MdSoundBond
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


abbrev Part.Valid (z : Part F n) :=
  Shelf.Ok z.z z.shape z.root z.owner z.fees z.endFee z.bits z.offer z.op z.edge

abbrev Part.Echo (z : Part F n) (gate : Set (Fin n) → Prop) (Λ : Set (Fin n)) :=
  Upper.Kept (Resonant gate Λ (orderTag n z.chart).Known) true 0
    z.shape z.owner z.fees z.endFee (signs z.bits) z.offer z.op

def after (P : Parent F I n k rel₀) (D : I → Act F n)
    (g f : Part F n) (log : Binder F) (stub : TagBase F) (mask : Mem Bool) : Shelf F :=
  imprint (dossier n g.z f.z log stub mask) g.piles f.piles f.z.board (graph P D g log)
    (extendBy f g log) (repoint n g.actual f.actual mask)

def residue (P : Parent F I n k rel₀) (D : I → Act F n)
    (g f : Part F n) (log : Binder F) (mask : Mem Bool) : Flip.Board F :=
  prune (repoint n g.actual f.actual mask) (cash (g.desk log) (graph P D g log) mask).2.2 true

structure Shown (P : Parent F I n k rel₀) (D : I → Act F n) (j : ℕ)
    (g f z : Part F n) (base : I → ℕ) (log : Binder F) (stub : TagBase F) (mask : Mem Bool)
    (Δ : Finset (Fin n)) (x y : Grid F) (Y : List (Fin n)) : Prop where
  verified : Certified P D g f base stub mask log j Δ x y
  colors : let a := dossier n g.z f.z log stub mask
    Colors a.notice a.orders a.lit a.cold P.base D base P.pieces a.upper a.tape
      z.chart Δ z.bits g.shape g.owner g.fees P.fees g.medium j g.bits
  reference : let a := dossier n g.z f.z log stub mask
    let j := graph P D g log
    z.chart = a.notice.script.refreshed n (simulate a.notice.script.1 a.notice.choices
      (a.main g.piles f.piles (cash a.desk j a.mask) (extendBy f g log))
      (a.ordinary g.piles f.piles f.z.board) x y)
  shown : Displayed n (dossier n g.z f.z log stub mask) z.z z.bits z.shape z.fees
    (keys (dossier n g.z f.z log stub mask) g.piles f.piles f.z.board
      (graph P D g log) (extendBy f g log))
  built : z.Valid
  file : z.z = after P D g f log stub mask
  covered : Covers P.pieces z.shape
  moves : ∃ moved, Upper.Align.Motion g.shape moved ∧ Fills P.pieces moved z.shape univ
  sizes : ∀ i, i ∈ Y ↔ i ∈ Δ
  change : z.shape.Changed P.axis z.owner Y
  prices : z.fees = twist Y (blend emb g.shape P.fees g.fees)
  col : signs z.bits = twist Y (blend emb g.shape P.base.side (signs g.bits))
  final : z.bits = finalColor (g.desk log).screen P.base D P.stream emb Y
  virtual : ∀ i j : Fin n, within (repoint n g.actual f.actual mask) i.val j.val = true ↔
    z.shape.internal i j

structure Unfolded (P : Parent F I n k rel₀) (D : I → Act F n)
    (g f z : Part F n) (log : Binder F) (mask : Mem Bool) (Y : List (Fin n))
    (W K : Form F (Fin n → F)) : Prop where
  transition : Nested.Restored z.shape P.axis z.owner g.shape.hidden (blend emb g.shape P.fees g.fees)
    (blend emb g.shape P.base.side (signs g.bits)) g.endFee
    (∑ i, Ledger.amounts P.base D i) (∑ i, NR53.Wedge.Spin.Deferred.Ledger.weights P.base D i) g.edge
    ((Ledger.chain P.base P.ops D P.stream).trans g.op) Y z.endFee K
  display : Upper.Display true z.shape z.owner z.fees z.endFee (signs z.bits) z.offer z.op z.edge
  left : Upper.Residue z.shape z.fees (signs z.bits) W
  table : K = W.plus z.medium
  old : Flipped (cash (g.desk log) (graph P D g log) mask) emb P.base D (g.desk log)
    P.stream Y (contactAt P D g) K (blend emb g.shape P.base.side (signs g.bits))
  report : Flip.Encodes (residue P D g f log mask) (Spin.physical W) z.bits

end NR15.Root.Cargo
