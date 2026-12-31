import NR53.WallRowOrder
import NR53.WallSlotFixed

/-! Fill the two banks of physical vectors and grade labels, with the anchor and the zero test row in the final two slots. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Ladder.Wall
open Finset UMP.HI UMP.HI.Reverse UMP.HI.PhaseLink UMP.HI.PhaseLink.Reduced
open UMP.HI.Face.Stair UMP.HI.Face.Stair.Layout UMP.Dictionary
open Bands Ordinary
open Ordinary.HI.Capture
variable {F X : Type} [Field F] [DecidableEq F] {i j k l : ℕ} {ι : Type*}
open UMP.Shell.Chain UMP.Shell.Chain.Probe
open Static Static.Records Static.Records.Plan Static.Join

open NR53.Shell (addr)
open UMP.Shell.Border

namespace Task
variable (d : Task F)
local notation "Δ" => Node d.n d.r d.N ⊕ Node d.n d.r d.N
local notation "Ξ" => UMP.Selection d.n
local notation "ρ" => d.ds.map Step2.pivot
local notation "ζ" => UMP.HI.Config.frozen (Reverse.setup d.s d.Z d.N) d.t d.a
local notation "θ" => d.t.tick d.J.val

variable (K : d.Kid)
local notation "λ₀" => lookupTip d.s d.Z d.t d.a d.H
local notation "Φ" => wallKids d.s d.Z d.t d.a d.H

def panel (w : Atlas F) (j : ℕ) (z : Reel.Data (Descriptor F)) (i : ℕ) : Sparse F × ℕ :=
  if i < z.1 then (Reel.read z i).2.2.1 else
  if i < 2*z.1 then (Reel.read z (i-z.1)).2.2.2 else
  if i = 2*z.1 then (atNode w (tipIndex w j),rootLevel w j) else (missing F,0)

abbrev choosePort := panel d.w d.idx d.sheets
abbrev num := 2*d.sheets.1 + 2
def vectors := tab (missing F) d.num fun i => (d.choosePort i).1
def levels := tab 0 d.num fun i => (d.choosePort i).2

set_option maxHeartbeats 950000 in
theorem select (x : d.arranged.V) :
    Codes d.s d.Z d.t d.a (d.choosePort (addr x)).1 (d.arranged.unmasked x) ∧
      (d.choosePort (addr x)).2 = d.arranged.slots x := by
  have e : d.arranged.m = d.sheets.1 := d.length_eq
  rcases x with i|i|(_|_)
  · have l := i.isLt.trans_eq e
    rw [choosePort,addr,panel,ite_eq_left l]
    exact ⟨(d.index_desc i).left,(d.index_desc i).lo⟩
  · have l := i.isLt
    have n : ¬d.arranged.m+i.val < d.sheets.1 := by omega
    have m : d.arranged.m+i.val < 2*d.sheets.1 := by omega
    have q : d.arranged.m+i.val-d.sheets.1 = i.val := by omega
    rw [choosePort,addr,panel,ite_eq_right n,ite_eq_left m,q]
    exact ⟨(d.index_desc i).right,(d.index_desc i).hi⟩
  · have h : ¬2*d.arranged.m < d.sheets.1 := by omega
    have p : 2*d.arranged.m = 2*d.sheets.1 := by omega
    rw [choosePort,addr,panel,ite_eq_right h,ite_eq_right (by omega : ¬2*d.arranged.m < 2*d.sheets.1),ite_eq_left p]
    exact ⟨d.axis_root,d.root_at d.J⟩
  · have h : ¬2*d.arranged.m+1 < d.sheets.1 := by omega
    have p : 2*d.arranged.m+1 ≠ 2*d.sheets.1 := by omega
    rw [choosePort,addr,panel,ite_eq_right h,ite_eq_right (by omega : ¬2*d.arranged.m+1 < 2*d.sheets.1),ite_eq_right p]
    refine ⟨codes_zero _,?_⟩
    change 0 = 2*d.h+1-(d.p+(2*d.h+1))
    omega

theorem addr_bound (x : d.arranged.V) : addr x < d.num := by
  have p := Wiring.room (d := d.arranged) x
  exact p.trans_eq (congrArg (fun n => 2*n+2) d.length_eq)

theorem flags_eq (r : d.R) : d.flags r = d.arranged.flags r := by
  unfold flags
  cases e : r.owner <;> rfl

def connection : d.arranged.Wiring where
  t := d.tickets
  distinct := d.permutation.nodup_iff.mpr (table_nodup d.c d.cut d.valid)
  bits := tab (false,false) d.sheets.1 d.colors
  V := d.vectors
  levels := d.levels
  marked i := by
    rw [tab_in _ _ (show i.val < d.sheets.1 from i.isLt.trans_eq d.length_eq)]
    exact (d.index_desc i).bits.trans (d.flags_eq _)
  coordinate x := by
    rw [vectors,tab_in _ _ (d.addr_bound x)]
    exact (d.select x).1
  graded x := by
    rw [levels,tab_in _ _ (d.addr_bound x)]
    exact (d.select x).2

abbrev solved := d.connection.book.block
theorem stored : StoresBlock d.s d.Z d.t d.a d.P d.H d.solved := d.connection.book.stored

end Task

end NR53.Ladder.Wall
