import NR15.Root.MdFolioMerge
import NR15.Root.MdQueryMatrix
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

variable {maps : Links} {board : Flip.Board F} {D₀ : NR53.Postorder.Split.Table}
  {p₀ : Mem ℕ} {grid : Grid F}

theorem lowered_eq (h : Ledger.Carries maps emb)
    (r : Slice.Raw n (Bands.colors n board.2.1) ν D₀ p₀)
    (v : Flip.Encodes board (Spin.physical G) (Bands.colors n board.2.1))
    (u : Match.Lined (Bands.colors n board.2.1)
      (Tidy.backed ν board.2.1 N H a (fun i => i ∈ Δ) (Spin.physical G)) grid)
    (e : ∀ i : Fin n, mask i.val = true ↔ i ∈ Δ) :
    (sourceRows n maps (board,mask)).matrix =
      Thin.gathered n N H a ν D₀ p₀ board.2.1 mask grid := by
  obtain ⟨j,t⟩ := board
  have w : j = n := v.size
  subst j
  exact Court.ordinary_board h r v u e

def lowQuery (n N H a : ℕ) (f : Scroller F) (mask : Mem Bool) :=
  Thin.gathered n N H a f.1.old f.2.1 f.2.2 f.1.board.2.1 mask (loadedRows n N H a f mask)

def highQuery (n N H a : ℕ) (g f : Scroller F) (mask marks : Mem Bool) (board : Flip.Board F) :=
  Court.completeRows n N H a f.1.old g.1.old f.2.1 g.2.1 f.2.2 g.2.2 f.1.board.2.1
    g.1.board.2.1 mask marks board

namespace Shown
variable (ans : Shown P₀ D j₀ g f z base log stub mask Δ x' y' Y)
  (cold : Reserve P₀ base stub N H a b M₀ f active flags)
  (hot : Stowed g N H a b M₀)
  (claim : Claim P₀ D base g f mask Δ)
include ans

variable (tr : Tilt.Travel n N H a b m z.shape z.owner z.fees z.bits z.chart D₀ p₀ z.lit)
  (sc : g.Left)
  (st : P₀.now g.shape g.owner g.fees (signs g.bits) log j₀ D)
  (u₀ : Unfolded P₀ D g f z log mask Y W K)
include hot cold claim st


omit ans in
theorem ordinary (q : (4*a+14)*(32*Δ.card) ≤ H*q₀) :
    (sourceRows n (g.desk log).log.route (f.z.board,mask)).matrix =
      lowQuery n N H a f.actual mask := by
  have c := (Stowed.ready cold.ready).tint
  have g₀ := cold.ready.ok.values
  have u := cold.ready.tray.bound.toRaw
  rw [← c] at u g₀
  exact lowered_eq st.2.2.log.link u g₀ (claim.lifted cold.toCold q) claim.taskMask

omit ans cold in
theorem marks (i : Fin n) : withdrawn (g.desk log) mask i.val = true ↔ i ∈ Δ := by
  have w := hot.closing (f:=g) (stub:=(fun _ => 0,g.chart)) (mask:=mask) st
  have t : ∀ i : Fin n, mask i.val = true ↔ i ∈ Δ.toList := fun i =>
    (claim.taskMask i).trans mem_toList.symm
  exact (w.mask_at t (listed P₀) (original n i)).trans
    ((Ledger.real_iff P₀.base Δ.toList emb P₀.stream i).trans mem_toList)

include tr sc
set_option maxHeartbeats 1600000 in
theorem principal (rows : lights g.bits ≤ lights f.bits)
    (q : (4*a+14)*(32*Δ.card) ≤ H*q₀) :
    (Masks.direct (graph P₀ D g log,withdrawn (g.desk log) mask)).matrix =
      highQuery n N H a g.actual f.actual mask (withdrawn (g.desk log) mask)
        (leader n N H a b M₀ g.actual f.actual log mask) := by
  have v := cold.toDormant.lead st hot rows claim q
  have l := cold.toDormant.graph_ok st hot
  have t : Bands.colors (Ledger.span n) (graph P₀ D g log).2.1 =
      inputColor (g.desk log).screen P₀.base D := funext l.color
  rw [← t] at v l
  have r := ans.merge cold hot tr sc
  rw [Part.shear,r.clear] at v
  exact Court.completed (B:=(graph P₀ D g log).2.1) (N:=N) (H:=H) (a:=a)
    (b₀:=f.lit) (b₁:=g.lit) cold.ready.tray.bound.toRaw hot.bound.toRaw v l
    claim.taskMask (marks hot claim st)

end Shown
end NR15.Root.Cargo
