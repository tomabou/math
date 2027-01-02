import NR15.Split.Masked
import NR15.Root.MdDeparture
import NR15.Root.MdCycleScene
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Stairs


open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Phys
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR15.Root NR15.Root.Mid NR15.Root.Pivot NR15.Root.Cargo
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset Matrix Module Skew
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n p k r i m j j₀ : ℕ} [NeZero n]
  {h : Pitch} {g f u : Part F n} {w : Fin p → ℤ}
  {N H a b M : ℕ} {c : Upper (Fin n)} {U : Finset ℕ}
  {tickets : vertices U → Ticket F n}
  {ρ : Fin n → Fin n} {π : Fin n → ℤ}


open NR15.Root.Solo NR53.Branched.Rescan.Period NR15.Flag.Macro NR15.Flag.Macro.Migrate
variable {I : Type} [Fintype I] [DecidableEq I] {q t : ℕ} {J : Selection p} {S S₀ : Selection r}
  {A : Mat F r p} {L : Prices r q} {task : Reprice.Task (Ordinary.Name p S₀) n}
  {O : Parent F I n k (mates (Branched.layout task))}
  {D : I → Act F n} {book : Binder F} {side : EntryData F}


open NR15.Tenure NR15.Payments NR15.Flag.Lobby
variable {E clocks : Mem ℕ} {deck : Deck F}

open NR53.Wedge.Spin.Crop
variable {e : Fin n ≃ Fin n} {m₁ : Chart.Marks F}
  {R : Parent F I n k (mates (Branched.layout (shift e task)))}
  {D' : I → Act F n}

theorem Tag.along (v : Tag task A J S O D g m₁)
    (shape : UpperFrame e.toEmbedding g.shape f.shape)
    (op : Tracks e.toEmbedding g.op f.op)
    (edge : f.edge = g.edge.pull (incl F e.toEmbedding))
    (tilt : f.bits = g.bits ∘ e)
    (tr : Tracks e.toEmbedding (O.op D) (R.op D')) :
    Tag (shift e task) A J S R D' f m₁ := by
  refine ⟨v.face.shifted (φ:=e) (fun _ => shape.hidden)
    (fun j => congrFun tilt j),fun sub => ?_⟩
  refine (v.saved sub).rename (e:=e) (Cycle.shift_pair (sub:=sub))
    (Cycle.shift_unit (sub:=sub)) (incl_axis (F:=F) e.toEmbedding) ?_
  intro x
  unfold Part.medium
  rw [edge,op.forest]
  change vac (g.medium.C (O.op D (push (incl F e.toEmbedding) x))) =
    vac ((g.medium.pull (incl F e.toEmbedding)).C (R.op D' x))
  rw [tr,Form.natural,vac_push]

theorem Tag.flight {X : Postorder.Split.Table} {Y : Mem ℕ}
    (v : Tag task A J S O D g m₁)
    (p : Flight g f e X Y)
    (c₁ : Cycle.Bound e O R)
    (d₁ : ∀ j, Cycle.Moved e (D j) (D' j)) :
    Tag (shift e task) A J S R D' f m₁ :=
  v.along p.shape p.tracks p.edge p.tilt (c₁.op d₁)


end NR15.Stairs
