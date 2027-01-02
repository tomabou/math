import NR15.Root.MdFolioLead
import NR15.Root.MdPhaseTicket
import NR15.Root.MdFolioRecord
import NR15.Root.MdCycleMixed
import NR15.Root.MdPeeled
import NR15.Root.MdPass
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

variable {D₀ : NR53.Postorder.Split.Table} {p₀ : Mem ℕ}
  (tr : Tilt.Travel n N H a b m z.shape z.owner z.fees z.bits z.chart D₀ p₀ z.lit)
  (sc : g.Left)
  (st : P₀.now g.shape g.owner g.fees (signs g.bits) log j₀ D)
  (u₀ : Unfolded P₀ D g f z log mask Y W K)
include hot cold tr sc


set_option maxHeartbeats 1800000 in
theorem merge :
    Reassembled n N H a g.chart f.chart z.chart g.lit f.lit z.lit
      (fun i => i ∈ Δ) := by
  have lc : NR15.Root.Migrate.Complete n (replica n P₀.fees f.chart) := by
    rw [← cold.price]
    exact calibrated_file cold.ready.ok.tape cold.ready.ok.length cold.ready.tray.rated
  have dc : NR15.Root.Migrate.Complete n
      (replica n (twist Y (blend emb g.shape P₀.fees g.fees)) z.chart) := by
    rw [← ans.prices]
    exact calibrated_file ans.built.tape ans.built.length ans.shown.rate
  exact mixed ans.verified ans.colors ans.reference sc lc dc P₀.data.off ans.sizes
    cold.sorted hot.deep tr.tint tr.bound.toRaw

include claim st u₀

set_option maxHeartbeats 1800000 in
theorem prune_ready (rows : lights g.bits ≤ lights f.bits)
    (q : (4*a+14)*(32*Δ.card) ≤ H*q₀) :
    let e := repoint n g.actual f.actual mask
    let r := cash (g.desk log) (leader n N H a b M₀ g.actual f.actual log mask) mask
    Flip.Encodes (prune e r.2.2 false)
      (Tidy.backed z.chart z.lit N H a (fun i => i ∈ Δ) (Spin.physical z.medium)) z.bits ∧
    Flip.Encodes (prune e r.2.2 true) (Spin.physical W) z.bits := by
  have r := ans.merge cold hot tr sc
  have d := tr.leaves.deep ans.built.lasting ans.built.tape
  rw [← tr.tint] at d
  exact r.pruned tr.bound.toRaw (hot.closing (f:=f) (stub:=stub) (mask:=mask) st)
    u₀.old (cold.toDormant.lead st hot rows claim q)
    ans.sizes ans.final u₀.display u₀.left u₀.table ans.built.tape
    ans.built.length tr.strong.ripe d ans.virtual

omit sc st u₀ in
theorem low_invoice :
    Tidy.LowInvoice n z.chart (fun i => i ∈ Δ) (32*Δ.card) N H a z.lit := by
  have h := claim.paid
  rw [cold.price] at h
  exact Colors.ticket_low (src:=g.File) (low:=f.File) (dst:=z.File) ans.colors
    ans.reference hot.deep tr.tint h

omit sc st u₀ in
theorem down (q : (4*a+14)*(32*Δ.card) ≤ H*q₀) :
    Tidy.Order n N H a m q₀ z.chart D₀ p₀ z.lit (fun i => i ∈ Δ) mask :=
  Tidy.arrange_low (tr.maid ans.built.tape ans.built.length ans.built.lasting)
    claim.taskMask (ans.low_invoice cold hot claim tr) q

set_option maxHeartbeats 1400000 in
theorem rebuild (rows : lights g.bits ≤ lights f.bits)
    (q : (4*a+14)*(32*Δ.card) ≤ H*q₀) :
    let e := repoint n g.actual f.actual mask
    let r := cash (g.desk log) (leader n N H a b M₀ g.actual f.actual log mask) mask
    Match.Lined (Bands.colors n z.lit)
      (lowTable z.chart z.lit N H a (Spin.physical z.medium))
      (Tidy.sweep n N H a z.chart D₀ p₀ z.lit mask false (prune e r.2.2 false).2.2) ∧
    Flip.Encodes (prune e r.2.2 true) (Spin.physical W) z.bits := by
  obtain ⟨lo,hi⟩ := ans.prune_ready cold hot claim tr sc st u₀ rows q
  refine ⟨(ans.down cold hot claim tr q).lowered ?_,hi⟩
  change Match.Lined (Bands.colors n z.lit) _ _
  rw [tr.tint]
  exact lo.row

end Shown
end NR15.Root.Cargo
