import NR15.Split.Early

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

/-- The suspended portion of the split. The equation for the physical matrix is
derived separately from the description of the cold and hot packets. -/
structure Ice (x : Launch h i task A w L O D J S book side j t g c U tickets ρ)
    (f : Part F n) : Prop where
  ready : Part.Ready f h.N h.H h.a h.b (h.width (i+1))
  chart : f.chart = (focus h i g.z).coldTape (scale h i)
  bits : f.bits = (focus h i g.z).tone n
  owner : f.owner = g.owner
  fees : f.fees = g.fees
  exit : f.endFee = fun j => (focus h i g.z).assign (scale h i) g.z.fee j.val
  edge : f.edge = nilForm F n
  part : f.op = x.segment
  quiet : Silent (orderTag n f.chart) g.owner g.fees (signs ((focus h i g.z).tone n))
    (tree g.shape U) ((focus h i g.z).coldStart (scale h i) g.shape U)
    (wait g.shape U) tickets 0 f.shape univ f.offer f.op
  space : f.shape.zone = c.hidden
  localOp : Frozen x.parent.base x.parent.ops (Spin.physical g.medium) (mat f.op)
  root : f.root = locked c.hidden g.root
  actual : f.actual = Lens.archive n (focus h i g.z) (scale h i) g.z g.cuts g.index g.grid

variable {x : Launch h i task A w L O D J S book side j t g c U tickets ρ}
namespace Ice
variable (s : x.Ice f)
include s

set_option maxHeartbeats 1100000 in
theorem part_band : Carve.band x.parent.base.area (Spin.physical g.medium) = Spin.physical f.medium := by
  obtain ⟨Q',E',r,e⟩ := x.active
  have eq : g.op = f.op.trans E' := by rw [s.part,e]
  have a := s.quiet
  have b : f.chart.1 = f.shape.nodes := s.ready.ok.length
  have d : Raw n f.bits f.chart f.cuts f.index := s.ready.tray.bound.toRaw
  rw [s.bits,s.chart] at d
  rw [s.chart] at a b
  unfold Part.medium
  rw [s.edge]
  exact (x.plan.split_contents x.data x.kit x.shelf x.split a b d r eq).1

theorem banded : Carve.band x.parent.base.area (Spin.physical f.medium) = Spin.physical f.medium := by
  rw [←s.part_band]
  ext i j
  by_cases p : included x.parent.base.area i j <;> simp [Carve.band,p]

theorem frozen : Frozen x.parent.base x.parent.ops (Spin.physical f.medium) (mat f.op) := by
  have v := s.localOp
  refine ⟨v.ordinary,v.action,?_,v.grade⟩
  intro j i a k b
  rw [← s.part_band,Carve.band, Matrix.of_apply,
    ite_eq_left (show included x.parent.base.area i k from ⟨j,a,b⟩)]
  exact v.contact j i a k b

end Ice
end Launch


end NR15.Stairs
