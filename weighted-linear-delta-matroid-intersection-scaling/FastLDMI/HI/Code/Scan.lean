import FastLDMI.HI.Code.Invoice

/-! # Compiled scans with a rebuilt rank directory -/
namespace FastLDMI.HI.Code
open LDMI Finset Sum

variable {T I R : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R]
    (z : Schedule T I R) (K : Type) [Field K] [DecidableEq K]

local notation "W" => V T I R
local notation "N" => size T I R
local notation "S" => Session T I R K
local notation "D" => Directory W
local notation "Input" => S × D

def scanSlot :
    Plan z K (fun p : ((Input) × ℕ) =>
      p.1.1.board.slot p.1.1.round z.real p.1.2 p.2)
      (fun p => 2100*(1 + toll p.1.1.board p.1.2 p.1.1.round p.2)) := by
  let a := Cell.left z K (Input) ℕ
  let i := Cell.right z K (Input) ℕ
  let b := a.fst.use .board
  let r := a.fst.use .round
  let ctx := (b.pair (a.snd.pair r)).pair i
  apply (ctx.plan.seq (slot z K)).cap
  intro x
  simp only [Atom.ticks]
  omega

def rawTime (p : Input) :=
  searchTime (p.1.board.slot p.1.round z.real p.2)
    (fun i => (scanSlot z K).time (p,i)) (HI.interval p.1.cursor z.axis.len)

def search :
    Plan z K (fun p : Input => p.1.board.test p.1.round p.1.cursor z.real p.2 z.axis.len)
      (fun p => 30*N + rawTime z K p) := by
  let lo := ((Cell.left z K S D).use .cursor).plan
  let hi : Cell z K (fun _ : Input => z.axis.len) 1 := .op (.len .vertex)
  let bounds := Plan.interval lo hi.plan
  let step := scanSlot z K
  refine ⟨_,.seek bounds.run step.run,fun p => ?_⟩
  have len : z.axis.len < N := by rw [axis_len]; exact size.support
  have h : bounds.time p ≤ 3+1+4+(z.axis.len-p.1.cursor)*4 := bounds.le p
  exact Nat.add_le_add_right (by omega) _

def directoryOf (s : S) :=
  Directory.build z.axis s.board.rank s.board.level s.board.assigned

def scanTime (s : S) :=
  1100 * (N + peak z s.board.rank + peak z (levelKey K s.board)) +
    rawTime z K (s,directoryOf z K s)

def scan : Plan z K z.scan (scanTime z K) := by
  let build := ((Cell.input z K S).use .board).plan.seq (directory z K)
  apply (build.letIn (search z K)).cap
  intro s
  change 1 + (3 + 1000 * (N + peak z s.board.rank + peak z (levelKey K s.board)) + 1) +
    2 + (30*N + rawTime z K (s,directoryOf z K s)) + 1 ≤ scanTime z K s
  have pos : 0 < N := size.pos
  unfold scanTime
  omega

variable {z K} {s : Session T I R K} {M : Mat (Axes T I) K}

theorem scan_bound (h : Good z M s) (bound : s.round < N) :
    scanTime z K s ≤
      10000 * (N + s.board.costPrefix s.round s.cursor (s.untilRow (Schedule.scan (K := K) z s))) := by
  have r : peak z s.board.rank ≤ N :=
    peak_bound z (fun i => (h.small i).le.trans size.support.le)
  have k : peak z (levelKey K s.board) ≤ N := by
    apply peak_bound
    intro i
    unfold levelKey
    split
    · exact (h.trees.toForest.bounded (u := i) ‹_›).trans bound.le
    exact Nat.zero_le _
  let dir := directoryOf z K s
  have idx : Indexed s.board dir := h.trees.toForest.directory z.axis h.small
  let t := fun i => (scanSlot z K).time ((s,dir),i)
  have cost (i : ℕ) : t i ≤ 2100*(1+toll s.board dir s.round i) := (scanSlot z K).le _
  have raw : rawTime z K (s,dir) ≤ 5000*
      (N + s.board.costPrefix s.round s.cursor (s.untilRow (Schedule.scan (K := K) z s))) := by
    unfold rawTime Schedule.scan
    rw [axis_len]
    exact idx.invoice (axis := z.real) (lo := s.cursor) cost s rfl
  unfold scanTime
  change 1100*(N + peak z s.board.rank + peak z (levelKey K s.board)) + rawTime z K (s,dir) ≤ _
  omega

end FastLDMI.HI.Code
