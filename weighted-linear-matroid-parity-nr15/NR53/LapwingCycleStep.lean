import NR53.TieLabOuterCall
import NR53.LapwingOuterWeights
import NR53.InitLabPeriodMotorStartAgain
import NR53.InitLabPeriodBroadProgram
import NR53.InitLabPeriodMotorOutcome
import NR53.InitLabPeriodMotorBands
import NR53.TieLabMeterCounts
import NR53.TieLabMeterSilent

/-! Separate physical period inputs from the mathematical snapshots they implement. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer.MiddleRun
open Finset Snapshot Phase Substitute.Pool Packing
open NR53.Interval Period Period.Bound
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {u N M k : ℕ} {δ P R C : ℝ}
  {b d : Board F}
  {X : Snapshot x.1.rows x.1.pairs x.2.1}
  {T₀ : I → ℝ} {Q₀ : I → ℕ}
open Renew Period.Stock.Meter
variable {i : Call F}

abbrev Snap (i : Call F) := Snapshot i.x.1.rows i.x.1.pairs i.x.2.1

structure Frame (i : Call F) where
  data : State F
  motor : Motor.State
  mask : Mem Bool
  snap : Snap i

abbrev Physical (F : Type) := Feed.Plain F × Motor.State

def Frame.board (s : Frame i) : Board F := ((s.mask,s.motor.tree.2),s.data)
def Frame.setting (s : Frame i) := cfg i.x i.u s.board
def Frame.read (s : Frame i) : Physical F := (Broad.before s.setting s.data,s.motor)

def initial (i : Call F) : Frame i :=
  let a := Forest.request i.x.1.rows i.x.1.pairs
    (recoverFees i.x.1.pairs (Feed.thin i.b.2)) (tree i.x i.b) i.b.2.1.2
  ⟨i.b.2,(a,0,true),i.b.1.1,view i.x i.b⟩

structure Coherent (s : Frame i) : Prop where
  selected : Rescan.selected s.setting s.data = s.snap.chosen
  active : Rescan.live s.setting s.data = s.snap.live
  marks : Rescan.marked s.setting = s.snap.marks
  now : Current s.setting i.x.1.matrix (markedCost i.c s.snap.marks) s.snap.dual s.data
  room : Rescan.Room s.setting s.data i.N
  light : Rescan.Light s.data i.N
  depth : Feed.DepthFit s.data i.N
  labels : Restart.Oriented s.snap.chosen s.data.2.1.2.2 s.data.2.1.2.1
  size : Motor.Size s.motor i.u i.N

structure Active (s : Frame i) : Prop extends Coherent s where
  position : ∃ w, Motor.Position i.x.1.matrix i.c i.u s.motor s.snap w

structure Ended (s : Frame i) : Prop extends Coherent s where
  ready : s.snap.Ready i.x.1.matrix i.c
  header : Motor.Header s.motor s.snap
  out : s.snap.live.card < i.u^5 ∨ Forest.separate s.motor.1 = true

/-! Initial fees, width and direction are recovered from the actual supplied surface. -/
theorem initial_header (i : Call F) :
    Motor.Header (initial i).motor (initial i).snap :=
  ⟨rfl,rfl,rfl,fun _ => chosen_iff.symm,rfl⟩

theorem initial_size (i : Call F) : Motor.Size (initial i).motor i.u i.N := by
  have a := i.mid.scope.space
  have b := i.mid.scope.count
  exact ⟨i.mid.scope.size,by change i.x.1.rows ≤ _; omega,
    by change i.x.1.rows ≤ _; omega,by change i.x.1.pairs ≤ _; omega⟩

theorem initial_active (i : Call F) : Active (initial i) := by
  have q := i.mid.data
  have p : 0 < (view i.x i.b).live.card := (pow_pos i.mid.scope.positive 5).trans_le i.mid.lower
  have f : Motor.chargesAt (initial i).motor i.x.1.pairs = markedCost i.c (initial i).snap.marks :=
    funext (recovered_fee q)
  obtain ⟨_,v⟩ := i.mid.scope.starts.full
  obtain ⟨_,_,_,z⟩ := (initial_header i).launch f i.mid.ready v p rfl rfl i.mid.regular
  obtain ⟨w,_,b⟩ := z.beginning rfl i.mid.lower i.mid.upper
  exact ⟨⟨rfl,rfl,rfl,q,i.mid.room,i.mid.light,i.mid.depth,i.mid.labels,initial_size i⟩,w,b⟩

/-! The final tape describes the very snapshot proved ready by the engine. -/
section
variable {s : Frame i}

theorem Ended.readback (g : Ended s) : view i.x s.board = s.snap := by
  have a : chosen i.x.1.pairs s.board.2.1.1 = s.snap.chosen := g.selected
  have b : chosen i.x.1.rows s.board.2.1.2 = s.snap.live := g.active
  have c : chosen i.x.1.pairs s.board.1.1 = s.snap.marks := g.marks
  have h : readTree i.x.1.rows (tree i.x s.board) = s.snap.dual := g.header.dual
  have t : Forest.count (tree i.x s.board)+1 = s.snap.vertices := by
    rw [g.ready.exactCount,← h]
    exact congrArg (· + 1) (Forest.live_count i.x.1.rows (tree i.x s.board)).symm
  unfold view
  rw [a,b,c,t,h]

theorem Ended.good (g : Ended s) : Good i.x i.c i.u i.N s.board := by
  have h := g.now.full
  rw [g.selected,g.active] at h
  refine ⟨?_,?_,g.now.ordered,g.now.sums,g.room,g.light,g.depth,?_⟩ <;> rw [g.readback]
  · exact g.ready
  · exact h
  · exact g.labels

theorem Ended.exit (g : Ended s) :
    (view i.x s.board).live.card < i.u^5 ∨ special i.x s.board = true := by
  rw [g.readback]
  by_cases a : s.snap.live.card < i.u^5
  · exact Or.inl a
  right
  have n := (pow_pos i.mid.scope.positive 5).trans_le (le_of_not_gt a)
  obtain ⟨_,v⟩ := i.mid.scope.starts.full
  obtain ⟨_,h,t⟩ := g.header.special_exit g.ready v n (g.out.resolve_left a)
  have f : ∀ j : Fin i.x.1.rows, s.board.2.1.2 j.val = true ↔ j ∈ s.snap.live := by
    have e : chosen i.x.1.rows s.board.2.1.2 = s.snap.live := g.active
    rw [← e]
    exact fun _ => chosen_iff.symm
  let m : Motor.State := (Forest.request i.x.1.rows i.x.1.pairs (fun _ => 0)
    (tree i.x s.board) s.board.2.1.2,0,true)
  have e : Motor.Header m s.snap := ⟨rfl,rfl,rfl,f,g.header.dual⟩
  exact (e.separate_iff h).mpr t

end

/-! The pass bound uses the ancestor-sensitive area inequality exported with the call. -/
section
variable {H : ℕ} {opening repair : ℕ → ℕ → ℝ}
  {s t : Frame i} {j : ℕ}

def limit (u : ℕ) := 30097*u^5*(u*12)

theorem limit_ok {cnt : NR53.Counts}
    (w : Windows i.u cnt j 0)
    (h : Snapshot.Prefix i.x.1.matrix i.c (view i.x i.b) s.snap cnt) : j ≤ limit i.u := by
  have a := i.mid.scope.space
  have p : i.x.1.rows+2 ≤ i.u^12 := by omega
  have q : i.u^12 < (2^i.u)^12 :=
    Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)
  rw [← pow_mul] at q
  have l : logFactor i.x.1.rows < i.u*12 := Nat.log_lt_of_lt_pow (by omega) (p.trans_lt q)
  exact (w.count i.mid.scope.positive (by omega : i.x.1.rows ≤ i.u^12)
    (i.boundedArea s.snap cnt h) (Nat.zero_le _)).trans (Nat.mul_le_mul_left _ l.le)

structure Passage (δ : ℝ) (M : ℕ) (P R : ℝ) (s t : Frame i) (stop : Bool) (C : ℝ) : Prop where
  resume : stop = false → Active t
  exit : stop = true → Ended t
  strict : s.motor.moving = true → t.snap.todo = s.snap.todo →
    stop = false ∧ t.motor.moving = true
  paid : ∃ b, Windows i.u b 1 stop.toNat ∧
    Tally i.x.1.matrix i.c δ i.u M P R s.snap t.snap b stop.toNat C
  funds : 1 ≤ C
  reserve : (↑(limit i.u+i.N : ℕ) : ℝ) ≤ C

abbrev Reply (i : Call F) := Frame i × Bool × ℝ

abbrev Visit (F : Type) [Field F] [DecidableEq F] :=
  (i : Call F) × {s : Frame i // Active s}

def returned (r : Reply i) := (!r.2.1,r.1.read,r.1.read)

structure Runner (F : Type) [Field F] [DecidableEq F] (δ : ℝ) (H : ℕ)
    (opening repair : ℕ → ℕ → ℝ) where
  apply : ∀ i : Call F, Frame i → Reply i
  correct : ∀ (i : Call F) (s : Frame i), Active s →
    Passage δ (H*i.N) (opening i.u i.N) (repair i.u i.N)
      s (apply i s).1 (apply i s).2.1 (apply i s).2.2
  program : Paced F (fun a : Visit F => a.2.val.read)
    (fun a => returned (apply a.1 a.2.val)) (fun a => (apply a.1 a.2.val).2.2)
    (fun a => logFactor (H*a.1.N))

end

end NR53.Branched.Rescan.Outer.MiddleRun
