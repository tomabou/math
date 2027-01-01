import FastLDMI.HI.Code.Delete

/-! # Exporting the frozen shell

The keep mask is computed once. After all removals the matrix is
materialized by a double loop, so the interface also serves a consumer
requiring ordinary dense arrays.
-/
set_option maxHeartbeats 900000
namespace FastLDMI.HI.Code
open LDMI Finset Sum Ledger
variable {T I R : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] (z : Schedule T I R)
    (K : Type) [Field K] [DecidableEq K]

local notation "W" => V T I R
local notation "N" => size T I R
local notation "F" => Frozen T I R K
local notation "S" => Session T I R K
local notation "D" => Mat W K

def dense : Plan z K (fun a : D => a) (fun _ => 100*N^2) := by
  let p := Cell.input z K ((D × W) × W)
  let f := p.fst.fst.entry p.fst.snd p.snd
  apply (Plan.vector .vertex (Plan.tab .vertex f)).cap
  intro x
  have len : z.axis.indices.length = Fintype.card W := z.axis.length_eq
  simp only [visit_const,Lane.axis,axis_len,len,size,Atom.ticks]
  ring_nf
  omega

def shellTime (f : F) :=
  1000*N*(1+f.cuts.length) + 200*N^2 + sweepTime z K (f,f.keep) z.reserve.indices

def shell : Plan z K (fun f : F => f.shell z.reserve) (shellTime z K) := by
  let f := Cell.left z K F (Finset R)
  let k := Cell.right z K F (Finset R)
  let table := (delete z K).seq (dense z K)
  let args := f.plan.pair (table.pair k.plan)
  let result := args.seq (project z K)
  apply ((retain z K).letIn result).cap
  intro x
  have pos : 0 < N := size.pos
  simp only [shellTime,id_eq]
  ring_nf
  omega

def exportTime (s : S) := 2000*N*(1+s.log.length) + shellTime z K s.freeze + 1

def exportShell : Plan z K (fun s : S => s.freeze.shell z.reserve) (exportTime z K) :=
  (freeze z K).seq (shell z K)

variable {z K} {M : Mat (Axes T I) K} {s : Session T I R K}

theorem export_bound (ok : Good z M s) (paid : Paid s) :
    exportTime z K s ≤ 630000*N^2 := by
  have cutCount : s.freeze.cuts.length ≤ s.log.length := by
    simp only [Session.freeze,prune,cuts]
    exact (List.length_filter_le ..).trans (List.length_map ..).le
  have n : Fintype.card I < N := size.real
  have m := ok.length
  have limit : 1+s.log.length ≤ 2*N := by omega
  have limit' : 1+s.freeze.cuts.length ≤ 2*N := by omega
  have x := Nat.mul_le_mul_left (2000*N) limit
  have y := Nat.mul_le_mul_left (1000*N) limit'
  have t := sweep_all (ok.prepared paid)
  have pos : 0 < N^2 := pow_pos size.pos _
  unfold exportTime shellTime
  rw [show 2000*N*(2*N) = 4000*N^2 by ring] at x
  rw [show 1000*N*(2*N) = 2000*N^2 by ring] at y
  omega

end FastLDMI.HI.Code
