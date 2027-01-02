import NR15.Split.Pieces
import NR15.Root.MdFolioPoint
import NR15.Root.MdFolioLock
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



open NR15.Root.Carve NR15.Root.Slice
local notation "act" => Lens.hiddenAt (fo) (Lens.cover (fo) (sc))
local notation "stub" => (Lens.cover (fo) (sc),g.chart)
local notation "led" => (Lens.dressAt (fo) (sc) g.z)

variable {x : Launch h i task A w L O D J S book side j t g c U tickets ρ}
namespace Ice
variable (s : x.Ice f)
include s

set_option maxHeartbeats 1400000 in
theorem cold :
    Cold x.parent (cs) (stub) h.N h.H h.a h.b (h.width (i+1)) f (act) side.2.2.1 := by
  refine ⟨s.ready,s.measured,x.plan.encodes x.data,?_,s.fees,s.owner,?_⟩
  · rw [s.bits];rfl
  have e := Cargo.seeded s.ready s.unions s.live x.prior.given.initial
  refine ⟨_,e,fun j => ?_⟩
  rw [s.owner,s.fees,s.exit,s.bits] at e
  have b : Spin.Blank f.shape.full f.edge := by
    rw [s.edge]
    exact fun _ _ _ => rfl
  have q := Slice.ContactsAt.gaze (r:=Solo.address f.shape f.root task) (κ:=f.chart)
    (E:=f.op) (M:=f.edge) s.ready.tray.bound.toRaw (preview_contacts s.ready)
  rw [s.bits] at q
  exact x.data.sealed s.quiet x.split s.frozen e b q j

theorem reserve (l : LightOrder n f.chart f.lit h.N h.H h.a) :
    Cargo.Reserve x.parent (cs) (stub) h.N h.H h.a h.b (h.width (i+1)) f (act) side.2.2.1 :=
  ⟨⟨s.cold,s.frozen,s.banded,l⟩,s.zone,s.covers,s.bones,
    fun j => (Weave.expose x.plan.freeze.canonical.filling x.kit.strong).2 j (mem_univ _)⟩

end Ice
end Launch


end NR15.Stairs
