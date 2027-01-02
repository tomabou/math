import NR15.Root.MdPopRest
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



open NR15.Root.Solo.Relaunch NR53.Repair.Actual.Middle.Veil
open NR15.Flag.Lookahead NR15.Flag.Lobby NR53.Branched.Restart
variable {X Y₀ : Selection p} {side₀ : EntryData F} {u₁ : Platform F} {ν₀ : Fin n → Prop}
   {t₁ L₁ L₂ : ℕ} {sub : S ⊆ S₀}
set_option maxRecDepth 5000
set_option maxHeartbeats 2600000



namespace Platform
variable (u : Platform F)

def station (n d N H a : ℕ) : Scroller F :=
  (NR15.Flag.Macro.stationary n d N H a u.marks u.tape.1 u.preview u.tape.1.board.2.2
    u.tape.2.1 u.tape.2.2 u.address u.signs₁ u.labels).1

def credit (n d N H M a q b t : ℕ) (ν : Fin n → Prop) :=
  NR15.Flag.Macro.Static n d N H M a q (4*(b+1)+5+t) ν
    u.marks u.tape.1 u.preview u.tape.2.1 u.tape.2.2 u.address u.signs₁ u.labels

end Platform

theorem Landed.preserve
    (w₀ : Config task A w L P₃ D J S log j₀ g)
    (v : Landed task w₀.legs.sub d₀ N H M a b t k₂ q₀ ν₀ u₁ g)
    (lg : Weave.Anchored N H a g.shape g.owner g.bits)
    (cap : Accessible n d₀ N H a b M₀ t)
    (md : Margin g.shape g.chart t₁) :
    u₁.credit n d₀ N H M a q₀ b t ν₀ ∧
    ∃ f : Part F n, f.actual = u₁.station n d₀ N H a ∧
      Frame task A w L P₃ D J S log u₁.side j₀ d₀ N H a b M₀ t₁ f ∧
      Rested N H a g f ∧ topForm f.edge f.op = topForm g.edge g.op ∧
      Tidy.LowInvoice n f.chart ν₀ k₂ N H a f.lit ∧
      (∀ j, Tidy.Invoice n g.chart ν₀ j → Tidy.Invoice n f.chart ν₀ j) := by
  have h := v.grant
  have a₀ := w₀.legs
  have b₀ := w₀.stock
  have c₀ := w₀.history
  rw [v.check] at a₀ b₀ lg
  rw [congrArg signs v.check] at c₀
  obtain ⟨run,f,eq,r,z₀,x₀,_,fee,form,_,clock,_,post,listen⟩ :=
    station_with_clock (side₀:=u₁.side) h a₀ lg b₀ c₀ cap md
  refine ⟨?_,f,?_,r,⟨v.ok,h.strong,r.ready.ok,r.ready.tray.strong,z₀,x₀,
    r.check.trans v.check.symm,?_,?_⟩,form,?_,post⟩
  · unfold Platform.credit Platform.address Platform.signs₁ Platform.labels
    rw [← v.actual]
    exact ⟨run.pos,run.scatter,run.pre,run.post,run.good,run.width,run.delay,run.cost⟩
  · unfold Platform.station
    rw [← v.actual]
    exact eq
  · rw [v.check,r.check]
    exact Clocked.cross clock h.ok.tape.clean.build.separate
      (owners b₀.2.1 r.config.stock.2.1) (fun _ q => q.elim)
  · intro rel Λ gate d e u
    rw [fee,form]
    exact listen _ _ _ d e u
  change Tidy.LowInvoice n f.actual.1.old ν₀ k₂ N H a f.actual.1.board.2.1
  rw [eq]
  exact h.low_after

end NR15.Root.Cargo
