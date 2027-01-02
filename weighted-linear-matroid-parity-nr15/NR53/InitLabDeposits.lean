import NR53.InitLabCapacity

/-! Store the seed, the signal array and the observed length in a uniform record. The horizon used earlier is never read as an actual record count. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv.Initial
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Phys.Uncut Phys.Reader.Collect Reserve.Borders Reserve.Strand
variable {F X : Type} [Field F] [DecidableEq F] {n m d k i j J l t dim : ℕ}
  {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {ρ : Fin n → ℕ} {S : Finset ℕ}
  {z : Carried F} {base : Mem ℕ} {g : Log.Book} {b : Mem ℕ × Mem ℕ}
  {u : Layers} {o : Bins}
open Front.Pulse.Journal Reserve.ByKey
variable {σ : Stream.Stamp} {ds : List Alarm.Record} {f : Grid F}

/-! Use an external column bound and an independent upper bound for the number of stops. Both may exceed the actual counts. The price separates initial work from the cost per tree operation. -/
section
variable {N s events misses : ℕ} {δ : ℝ}

section

structure Bounds (x : Cabinet F) (n k d m N s : ℕ) : Prop where
  axes : n+1 ≤ N
  rows : x.1.1.1.1.1.2+1 ≤ m
  side : m ≤ N
  stack : mass n (Phys.Roll.layer x) ≤ d
  count : d ≤ 10*N
  steps : k ≤ 44*(m*N)
  live : 0 < s

def volumeWork (m N : ℕ) := m*N*logFactor N^3
def priceUnit (N s : ℕ) := s*logFactor N^2
def totalWork (m N s : ℕ) := m*N*s*logFactor N^5

theorem unit_one (N : ℕ) (h : 0 < s) : 1 ≤ priceUnit N s :=
  Nat.mul_pos h (pow_pos (logFactor_pos _) _)

theorem total_eq (m N s : ℕ) : totalWork m N s = volumeWork m N * priceUnit N s := by
  unfold totalWork volumeWork priceUnit
  ring

namespace Bounds
variable (h : Bounds x n k d m N s)
include h

theorem positive : 0 < m := Nat.succ_pos _ |>.trans_le h.rows

theorem wide : n ≤ N := (Nat.le_succ _).trans h.axes

theorem tall : N ≤ m*N := Nat.le_mul_of_pos_left _ h.positive

theorem one : 1 ≤ m*N := (Nat.succ_pos _).trans_le (h.axes.trans h.tall)

theorem area : (x.1.1.1.1.1.2+1)*(n+1) ≤ m*N := Nat.mul_le_mul h.rows h.axes

theorem logarithm : logFactor n ≤ logFactor N := logFactor_mono h.wide

theorem square : (logFactor n+1)^2 ≤ 4*logFactor N^2 := by
  have e : logFactor n+1 ≤ 2*logFactor N := by
    have := h.logarithm
    have := logFactor_pos N
    omega
  exact (Nat.pow_le_pow_left e 2).trans_eq (by ring)

theorem volume_le : volumeWork m N ≤ totalWork m N s := by
  rw [total_eq]
  exact Nat.le_mul_of_pos_right _ (unit_one N h.live)

end Bounds

theorem base_volume (m N : ℕ) : m*N ≤ volumeWork m N :=
  Nat.le_mul_of_pos_right _ (Nat.one_le_pow 3 _ (logFactor_pos _))

theorem log_volume (m N : ℕ) : m*N*logFactor N ≤ volumeWork m N :=
  Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)

theorem log_bound {u N : ℕ} (h : u ≤ 45*(N*N)) : logFactor u ≤ 10*logFactor N := by
  have g : N+2 < 2^(logFactor N+1) := Nat.lt_pow_succ_log_self (by decide) _
  have b : u+2 ≤ 2^6 * (N+2)^2 := by nlinarith
  have l := b.trans_lt (Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_left g (by decide : (2:ℕ) ≠ 0)) (by decide : (0:ℕ) < 2^6))
  rw [← pow_mul,← pow_add] at l
  have f : logFactor u < 6+(logFactor N+1)*2 := Nat.log_lt_of_lt_pow (by omega) l
  have := logFactor_pos N
  omega

end

/-! The heap height and both scalar logarithms are controlled by the same external parameter. Each operation uses at most a constant times the window width times a squared logarithm. -/
namespace Bounds
variable (h : Bounds x n k d m N s)

section

include h

theorem reach : logFactor (n+k) ≤ 10*logFactor N := by
  have a := h.wide
  have b := h.tall
  have l := h.steps
  have y := Nat.mul_le_mul_right N h.side
  apply log_bound
  omega

theorem stack_log : logFactor (d+1) ≤ 10*logFactor N := by
  have a := h.axes
  have b := h.tall
  have l := h.count
  have y := Nat.mul_le_mul_right N h.side
  apply log_bound
  omega

theorem height : scanHeight n k + 1 ≤ 750*logFactor N :=
  (horizon_log (n+k)).trans ((Nat.mul_le_mul_left 75 h.reach).trans_eq (by ring))

theorem speed : unitPrice n (scanHeight n k) (2*s) ≤ 40000000*priceUnit N s := by
  have a : perInsert (scanHeight n k) ≤ 18000000*logFactor N^2 :=
    (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left h.height 2)).trans_eq (by ring)
  have b := h.height
  have e := h.logarithm
  have l := logFactor_pos N
  have j : logFactor N ≤ logFactor N^2 := Nat.le_self_pow (by decide) _
  have u := Nat.le_mul_of_pos_right s (Nat.one_le_pow 2 _ l)
  have v := Nat.le_mul_of_pos_left (logFactor N^2) h.live
  unfold unitPrice explicitRate OrderTree.access priceUnit
  omega

theorem product {a C : ℕ} (g : a ≤ C*volumeWork m N) :
    a*unitPrice n (scanHeight n k) (2*s) ≤ (C*40000000)*totalWork m N s := by
  rw [total_eq]
  exact (Nat.mul_le_mul g h.speed).trans_eq (by ring)

theorem transfer {a C : ℕ} (g : a ≤ C*volumeWork m N) :
    a ≤ C*totalWork m N s := g.trans (Nat.mul_le_mul_left C h.volume_le)

end

/-! Loading the dictionary, naming the initial order tree and preparing the tight rectangle are charged independently. -/
section

include h

theorem name_cost : nameTimeCost n k ≤ 200*volumeWork m N := by
  have l : n+2 ≤ 2*(m*N) := by
    have := h.axes
    have := h.tall
    omega
  have e := Nat.mul_le_mul l (Nat.pow_le_pow_left h.reach 2)
  have t := Nat.mul_le_mul_left (2*(m*N)*100)
    (Nat.pow_le_pow_right (logFactor_pos N) (by decide : 2 ≤ 3))
  exact e.trans ((show 2*(m*N)*(10*logFactor N)^2 = 2*(m*N)*100*logFactor N^2
    by ring).le.trans (t.trans_eq (by unfold volumeWork;ring)))

theorem fill : Log.fillCost n (scanHeight n k) ≤ 36000000*totalWork m N s :=
  (height_cost n k).trans ((Nat.mul_le_mul_left 180000 (h.transfer h.name_cost)).trans_eq
    (by ring))

theorem directory_cost :
    BranchOrder.buildTime (BranchOrder.chart n x) d ≤ 26*volumeWork m N := by
  have l : (n+1)*(x.1.1.1.1.1.2+1) ≤ m*N := (Nat.mul_comm _ _).le.trans h.area
  have t : (n+1)*((x.1.1.1.1.1.2+1)*logFactor (d+1)) ≤ 10*volumeWork m N := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul l h.stack_log).trans
      ((show m*N*(10*logFactor N) = 10*(m*N*logFactor N) by ring).le.trans
        (Nat.mul_le_mul_left 10 (log_volume ..)))
  have z := base_volume m N
  have a := h.axes
  have b := h.tall
  have u := h.rows
  have y := h.side
  have f := h.count
  simp only [BranchOrder.buildTime,BranchOrder.tableTime,BranchOrder.timeOne,BranchOrder.chart]
  omega

theorem raw_bound : rawCost x n k d ≤ 227*totalWork m N s := by
  have l : (n+1)*(x.1.1.1.1.1.2+1) ≤ volumeWork m N :=
    (Nat.mul_comm _ _).le.trans (h.area.trans (base_volume m N))
  have a := h.name_cost
  have b := h.directory_cost
  apply h.transfer
  unfold rawCost setupCost
  omega

end

/-! Every stored representative and every axis is charged. The cost to look up an initial segment includes its logarithmic search. -/
section

include h

theorem due : dueCap x n ≤ 21*N := by
  have := h.stack
  have := h.count
  have := h.wide
  unfold dueCap
  omega

theorem due_volume : dueCap x n ≤ 21*volumeWork m N :=
  h.due.trans (Nat.mul_le_mul_left _ (h.tall.trans (base_volume m N)))

theorem tree_volume : n*Nat.log 2 n ≤ volumeWork m N := by
  have l : Nat.log 2 n ≤ logFactor N := Nat.log_mono_right (h.wide.trans (Nat.le_add_right ..))
  exact (Nat.mul_le_mul (h.wide.trans h.tall) l).trans (log_volume m N)

theorem axis : axisCap x n ≤ 200*volumeWork m N := by
  have a := h.area.trans (base_volume m N)
  have b : mass n (Phys.Roll.layer x) ≤ 10*volumeWork m N :=
    (h.stack.trans h.count).trans (Nat.mul_le_mul_left _ (h.tall.trans (base_volume ..)))
  have t := h.tree_volume
  have d := h.due_volume
  have e : n*(16*x.1.1.1.1.1.2+16) ≤ 16*volumeWork m N := by
    have z : n*(16*x.1.1.1.1.1.2+16) ≤ 16*((x.1.1.1.1.1.2+1)*(n+1)) := by nlinarith
    exact z.trans (Nat.mul_le_mul_left _ a)
  simp only [axisCap]
  omega

theorem lookup : prompt n x.1.1.1.1.1.2 ≤ 8*(m*logFactor N) := by
  have r := h.rows
  have a : x.1.1.1.1.1.2 + x.1.1.1.1.1.2 + 1 ≤ 2*m := by omega
  have b := Nat.mul_le_mul a h.logarithm
  rw [Nat.mul_assoc] at b
  have e := Nat.le_mul_of_pos_right m (logFactor_pos N)
  unfold prompt
  omega

theorem shelf : shelfCap x n ≤ 169*volumeWork m N := by
  have r : dueCap x n * prompt n x.1.1.1.1.1.2 ≤ 168*(m*N*logFactor N) :=
    (Nat.mul_le_mul h.due h.lookup).trans_eq (by ring)
  have l := r.trans (Nat.mul_le_mul_left _ (log_volume m N))
  have t := h.tree_volume
  unfold shelfCap
  omega

end

/-! Scaled reserves for the initial ranks, the assignment of axis handles and the retained memo tables. -/
section

include h

theorem ranks : openingBudget x n (logFactor n) ≤ 141616*volumeWork m N := by
  have l := h.logarithm
  have g := logFactor_pos N
  let A := m*N*logFactor N
  have t : (17020+544*logFactor n)*((x.1.1.1.1.1.2+1)*(n+1)) ≤ 17564*A :=
    (Nat.mul_le_mul (by omega : 17020+544*logFactor n ≤ 17564*logFactor N)
      h.area).trans_eq (by unfold A;ring)
  have b : mass n (Phys.Roll.layer x) ≤ 10*A :=
    (h.stack.trans h.count).trans (Nat.mul_le_mul_left 10
      (h.tall.trans (Nat.le_mul_of_pos_right _ g)))
  have e : 1784*mass n (Phys.Roll.layer x) +
      (17020+544*logFactor n)*((x.1.1.1.1.1.2+1)*(n+1)) ≤ 35404*A := by omega
  exact (Nat.mul_le_mul h.square e).trans_eq (by unfold A volumeWork;ring)

theorem due_work :
    dueCap x n * unitPrice n (scanHeight n k) (2*s) ≤ 840000000*totalWork m N s :=
  h.product h.due_volume

theorem memo :
    memoCap x n (logFactor n) (unitPrice n (scanHeight n k) (2*s)) ≤
      5691160000000*totalWork m N s := by
  have a := h.product h.ranks
  have t := h.product h.axis
  have d := h.due_work
  unfold memoCap
  omega

theorem credit :
    Log.fillCost n (scanHeight n k) + (openingBudget x n (logFactor n) + dueCap x n)*
      unitPrice n (scanHeight n k) (2*s) ≤ 5665516000000*totalWork m N s := by
  have a := h.product h.ranks
  have t := h.fill
  have d := h.due_work
  rw [Nat.add_mul]
  omega

end

end Bounds

end

end NR53.Front.Look.ScanEnv.Initial
