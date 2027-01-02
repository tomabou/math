import NR15.Tier.EeStorm
import NR15.Tier.GaStorm
import NR15.Tier.DqStorm
import NR15.Tier.FaStorm
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Solo.Relaunch
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open NR15.Root.Slice NR15.Root.Needles
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H a b : ℕ} [NeZero n]
  {κ : Replace.Packet F} {χ : Fin n → Bool}
  {v : Mem Bool} {D : Postorder.Split.Table} {p₀ : Mem ℕ}

variable {K : Matrix (Fin n) (Fin n) F} {V : Grid F}
  {ι : Type*} {T : ι → ℝ} {δ : ℝ}
  {ns Ns Hs as₀ bs : ι → ℕ} {ls : ι → Mem Bool}
  {ps : ι → Mem ℕ} {Ds : ι → Postorder.Split.Table} {ks : ι → Replace.Packet F}

open NR53.Nested NR53.Wedge.Spin.Deferred.Nested.Cut

open NR15.Root.Cargo NR15.Root.Pivot NR15.Root.Mid NR15.Digit NR15.Flag
open NR53.Branched.UpperFile NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phase NR53.Wedge.Recover
variable {t : Stage F} {X : t.Snapshot} {S₀ : Selection t.rows}
  {u : NR15.Port.Data F} {e : Reprice.Task (Ordinary.Name t.pairs S₀) n}
  {c : Upper (Fin n)} {r ρ : Fin n → Fin n} {π τ : Fin n → ℤ}
  {s : Fin n → Bool} {Q : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {A : Form F (Fin n → F)}
  {z : Shelf F} {x : Pivot.Scroller F}

open NR53.Branched.Restart NR53.Phys.Recording
open NR15.Flag.Macro.Migrate NR53.Wedge.Spin.Crop
open NR15.Tier.Study (span)
open NR53.Phys.Reader

variable {η : Replace.Packet F} {p₁ l w : Mem ℕ} {σ : Fin n ≃ Fin n}
    {ξ : Upper (Fin n)} {P : FamilyOut F (Fin n)}
    {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

open NR53.Branched.Reduce NR53.Branched.Reduce.Peel NR15.Cedar

open NR53.Wedge.Spin.Deferred.Nested NR53.Wedge.Spin.Crop
variable {z₁ : Shelf F}

open NR53.Wedge.Spin.Deferred.Nested.Cycle
variable {L : NR15.Port.Book F}

variable {g : Cargo.Part F n} {side₀ : EntryData F}

def unload (N H a : ℕ) (x : Pivot.Scroller F) :=
  let y := x.1
  Pivot.wheel y (unroll y.width N H a y.old x.2.1 x.2.2 y.board.2.1 y.board.2.2) x.2.1 x.2.2

theorem unload_bill (ok : Cargo.Part.Ready g N H a b H) :
    Lines N H a g.actual ∧ Pivot.Filed g.actual N H a b H := by
  have s₀ : Spacious n N H a b g.z g.cuts g.index g.shape g.owner g.fees g.bits :=
    ⟨ok.tray.toStored,ok.tray.room,ok.tray.tint,ok.tray.leaves,ok.tray.count,ok.tray.rows,ok.tray.run⟩
  obtain ⟨_,y,v⟩ := install s₀
  constructor
  · unfold Lines
    rw [show g.actual.1.width = n from ok.ok.width]
    exact ⟨⟨‹NeZero n›,y⟩,⟨‹NeZero n›,_,v⟩⟩
  unfold Pivot.Filed
  rw [show g.actual.1.width = n from ok.ok.width]
  exact ⟨‹NeZero n›,ok.tray.permit⟩

theorem unloaded (ok : Cargo.Part.Ready g N H a b H) :
    Shelf.Ok (unload N H a g.actual).1 g.shape g.root g.owner g.fees g.endFee
      g.bits g.offer g.op g.edge := by
  have s₀ : Spacious n N H a b g.z g.cuts g.index g.shape g.owner g.fees g.bits :=
    ⟨ok.tray.toStored,ok.tray.room,ok.tray.tint,ok.tray.leaves,ok.tray.count,ok.tray.rows,ok.tray.run⟩
  obtain ⟨_,_,v⟩ := install s₀
  have y : Flip.Encodes (unload N H a g.actual).1.board
      (Spin.physical (forestForm g.edge g.op)) g.bits := by
    refine ⟨ok.ok.width,ok.ok.values.color,?_,ok.ok.values.alt,ok.ok.values.graded⟩
    change Match.Lined g.bits (Spin.physical (forestForm g.edge g.op))
      (unroll g.z.width N H a g.z.old g.cuts g.index g.z.board.2.1 g.grid)
    have k := entered_unroll v ok.lined
    rw [ok.tray.tint] at k
    rw [ok.ok.width]
    exact k
  refine ⟨ok.ok.width,ok.ok.tape,ok.ok.length,ok.ok.uniform,ok.ok.direct,
    ok.ok.openAt,y,ok.ok.fees,ok.ok.names,ok.ok.virtual,ok.ok.fixed,ok.ok.labels,
    ok.ok.leaves,ok.ok.lasting,ok.ok.scope⟩

end NR15.Root.Solo.Relaunch
