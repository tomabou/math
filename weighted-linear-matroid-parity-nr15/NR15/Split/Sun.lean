import NR15.Split.Ice
import NR15.Split.Quiet
import NR15.Root.MdPopEntry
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

local notation "fo" => focus h i g.z
local notation "sc" => scale h i
local notation "col" => Lens.tone (fo) n
local notation "hotTape" => Lens.activeTape (fo) (sc)
local notation "cs" => Lens.coldStart (fo) (sc) g.shape U
local notation "frozenTape" => Lens.coldTape (fo) (sc)
local notation "initial" => Binder.initial (Prod.snd (Prod.snd (Lens.dressAt (fo) (sc) g.z))) F
local notation "startFee" => (fun j : Fin n => Lens.assign (fo) (sc) g.z.fee j.val)

namespace Launch
variable (x : Launch h i task A w L O D J S book side j t g c U tickets ρ)


open NR15.Root.Carve NR15.Root.Slice
local notation "act" => Lens.hiddenAt (fo) (Lens.cover (fo) (sc))
local notation "stub" => (Lens.cover (fo) (sc),g.chart)
local notation "led" => (Lens.dressAt (fo) (sc) g.z)

structure Sun (x : Launch h i task A w L O D J S book side j t g c U tickets ρ)
    (u : Part F n) : Prop where
  ready : Part.Ready u h.N h.H h.a h.b (h.width i)
  shape : u.shape = c
  bits : u.bits = (focus h i g.z).tone n
  fees : u.fees = fun j => (focus h i g.z).assign (scale h i) g.z.fee j.val
  config : Config task A w L x.parent x.writer J S
    (Binder.initial (Lens.dressAt (focus h i g.z) (scale h i) g.z).2.2 F)
    (h.rows+Fintype.card (vertices U)) u
  input : reads u.medium (x.parent.op x.writer) = reads g.medium (O.op D)
  shadow : Weave.Shadow u.bits ((focus h i g.z).activeTape (scale h i)) u.bits u.chart
  actual : u.actual = Lens.showcase n h.N h.H h.a h.b (h.width (i+1))
    (focus h i g.z) (scale h i) g.z g.cuts g.index g.grid

include x
theorem head : (col) = rowBits n h.rows := x.color.trans x.prior.check

theorem upper_count :
    ((range n).filter (fun j => Lens.bits (fo) j)).card ≤ h.rows := by
  rw [← card_range h.rows]
  refine card_le_card ?_
  intro j e
  obtain ⟨l,q⟩ := mem_filter.mp e
  have a : (col) ⟨j,mem_range.mp l⟩ = true := q
  rw [x.head] at a
  exact mem_range.mpr (of_decide_eq_true a)

omit x
variable {x : Launch h i task A w L O D J S book side j t g c U tickets ρ}
namespace Sun
variable (y : x.Sun u)
include y

theorem given : Given task side u := by
  refine preserve_access x.prior.config y.config x.prior.given y.input ?_
  intro j a
  rw [y.shape] at a
  rw [y.fees]
  exact x.split.cold j fun l p => a (c.hidden_subset
    (x.data.layout.filling.subset (mem_univ l) p))

theorem fresh (hi : i ≤ h.d) : FreshCut h i u := by
  have m := chosen_rule x.prior.ready x.plan
  rw [← y.shape,← x.color,← y.bits] at m
  exact guided (Stowed.ready y.ready) m hi

theorem check : u.bits = rowBits n h.rows := y.bits.trans x.head

theorem log_bound (sz : h.rows ≤ n) :
    h.rows + Fintype.card (vertices U) ≤ h.H*h.H/4 := by
  have p := (Stowed.ready y.ready).groups y.config.stock
  have l : Rank.lights u.bits = h.rows := by rw [y.check,count_front sz]
  have a : 100*Rank.lights u.bits+10 ≤ h.H*h.H := y.ready.tray.rows
  omega

theorem safe (sz : h.rows ≤ n) :
    LogSafe h 0 x.writer (h.rows+Fintype.card (vertices U)) :=
  .begin_at _ (y.log_bound sz)

end Sun
end Launch


end NR15.Stairs
