import NR15.Flag.GlassChartPay
import NR15.Flag.GlassRowPay
import NR53.TieLabObserveStart

/-! The packet, a true rectangular first-contact table, the completed
root labels and the leaf charges are sufficient to install the exact
postorder piles as a delayed array with logarithmic read delay. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Glass
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k t m n w d : ℕ}
    {q : Mem ℤ} {x : Mem ℕ} {y : Mem F}
    {ι : Type*} {T U : ι → ℝ}

variable {κ : Replace.Packet F} {u : Ids}

open NR53.Branched NR53.Branched.Refill
open NR53.Postorder.Split NR53.Contacts.Remap NR53.Repair.Actual NR53.Repair.Actual.Forest
open NR15.Root
variable {D : NR53.Postorder.Split.Table} {p₀ : Mem ℕ} {χ : Fin n → Bool}
    {x₀ : Refill.File F}


abbrev Pack (F : Type) :=
  (Glass.Form F × Mem ℕ × Mem ℤ) × Postorder.Split.Table × Mem ℕ

namespace Pack
variable (x : Pack F)
abbrev row := x.1.1
abbrev tags := x.1.2.1
abbrev charges := x.1.2.2
abbrev width := x.row.width
abbrev size := x.row.rows
abbrev tape := x.row.tape
abbrev stamps : Signs F := ((x.width,x.tape),x.2)
def file := NR53.Repair.Actual.page x.width x.size x.tags x.charges x.tape x.row.blocks
def program : Fast.Input F := (x.file,charts x.stamps)
def bill := ((x.size:ℝ)+x.2.1.1+2)*x.row.charge
def delay := logFactor x.2.1.1
def Good := Fast.Good x.file (charts x.stamps)

theorem check [NeZero n] (e : x.width = n)
    (h : Slice.Raw n χ x.tape x.2.1 x.2.2) : x.Good := by
  unfold Good charts
  have b : x.stamps.1.1 = n := e
  rw [b]
  exact Charts.ready h rfl e

theorem row_le : x.row.fee ≤ x.bill :=
  mul_le_mul_of_nonneg_right (by unfold size;linarith [Nat.cast_nonneg (α:=ℝ) x.2.1.1])
    (zero_le_one.trans (Merge.floor _))

theorem charts_le : rate x.stamps ≤ x.bill := by
  change ((x.2.1.1:ℝ)+1)*x.row.charge ≤ _
  exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) x.size])
    (zero_le_one.trans (Merge.floor _))

theorem speed : Fast.timing x.program ≤ x.bill := by
  change (x.tape.1:ℝ)+((x.2.1.1:ℝ)+1)*((x.width:ℝ)+1) ≤ _
  have a : (x.tape.1:ℝ) ≤ x.row.charge :=
    (Nat.cast_le.mpr (Nat.le_add_left x.tape.1 x.width)).trans (Merge.base _)
  have b : (x.width:ℝ)+1 ≤ x.row.charge := by
    rw [← Nat.cast_add_one]
    exact le_trans (Nat.cast_le.mpr (show x.width+1 ≤ x.width+x.tape.1+2 by omega))
      (le_mul_of_one_le_right (by positivity) (by simp))
  refine (add_le_add a (mul_le_mul_of_nonneg_left b (by positivity))).trans ?_
  rw [← one_add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) x.size])
    (zero_le_one.trans (Merge.floor _))

theorem floor : 1 ≤ x.bill := (Fast.time_pos x.program).trans x.speed
end Pack

theorem paid_pack (a : ι → Pack F) : Paid F a (Pack.program ∘ a) (Pack.bill ∘ a) := by
  have v : Budget (Pack.bill ∘ a) := fun i => (a i).floor
  have g := Paid.input (F:=F) (a:=a) (T:=Pack.bill ∘ a)
  have q := (g.fst.fst.seq (Glass.Form.paid_blocks _ |>.mono (fun i => (a i).row_le)))
  have b : Fixed F (fun x : Pack F × Mem (Grid F) =>
    NR53.Repair.Actual.page x.1.width x.1.size x.1.tags x.1.charges x.1.tape x.2) := by circuit
  have c : Fixed F (fun x : Pack F => x.stamps) := by circuit
  exact ((g.pair q).thenFixed b v).pair ((g.thenFixed c v).seq
    ((paid_charts _).mono (fun i => (a i).charts_le)))

abbrev Desk (F : Type) := Pack F × Addr × Mem F
namespace Desk
variable (z : Desk F)
abbrev pack := z.1
abbrev file := z.pack.file
abbrev addr := z.2.1
abbrev mark := z.2.2
def launch := Restart.depot z.file z.addr z.mark
def start := Branched.start z.launch 0
def total := z.pack.bill
def delay := z.pack.delay
end Desk

theorem launch_paced (a : ι → Desk F) (h : ∀ i, (a i).pack.Good) :
    Paced F a (Desk.launch ∘ a) (Desk.total ∘ a) (Desk.delay ∘ a) := by
  have v : Budget (Desk.total ∘ a) := fun i => (a i).pack.floor
  have c := Paid.input (F:=F) (a:=a) (T:=Desk.total ∘ a)
  have f := c.fst.seq (paid_pack _)
  have u := f.seq ((Observed.paid_visible _ h).mono (fun i => (a i).pack.speed))
  have p := (f.paced (Desk.delay ∘ a)).seq
    ((Fast.Frozen.from_file _ h).mono (fun i => (a i).pack.speed))
  let X := (Desk F × Fast.Input F) × Mem ℕ × Mem ℤ
  have b : Fixed F (fun x : X =>
    let z := x.1.1
    let w := x.1.2.1
    ((((w.width,w.rows),x.2.1,w.blocks w.count,z.mark),x.2.2),z.addr.2.2)) := by circuit
  exact (((c.pair f).pair u).thenFixed b v).paced _ |>.pair p

end NR15.Flag.Glass
