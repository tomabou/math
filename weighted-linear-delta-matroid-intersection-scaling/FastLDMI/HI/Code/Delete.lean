import FastLDMI.HI.Code.Project

/-! # Stripping nonsplit pairs

The right fold processes reserve positions in descending order.
The cost of each matrix update comes from the sparse-row test on the
actual intermediate table, after all later updates have been applied.
-/
set_option maxHeartbeats 1200000
namespace FastLDMI.HI.Code
open LDMI Finset Sum
variable {T I R : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] (z : Schedule T I R)
    (K : Type) [Field K] [DecidableEq K]

local notation "W" => V T I R
local notation "N" => size T I R
local notation "F" => Frozen T I R K
local notation "D" => Mat W K
local notation "J" => F × Finset R
local notation "P" => ((J) × R) × D

def peel (p : P) :=
  let j := p.1.2
  if j ∈ p.1.1.1.used ∧ j ∉ p.1.1.2 then strip p.2 (bud j) (tip j) else p.2

def peelTime (p : P) :=
  let j := p.1.2
  200 + if j ∈ p.1.1.1.used ∧ j ∉ p.1.1.2 then
    100000*(N + N*(delDirty K (p.2,bud j,tip j)).card)
  else 0

def thinStep : Plan z K (fun p : P => peel K p) (peelTime K) := by
  let p := Cell.input z K (P)
  let used := p.fst.fst.fst.use .frozenUsed
  let k := p.fst.fst.snd
  let j := p.fst.snd
  let test := (used.has j .reserve).and (k.has j .reserve).not
  let args := p.snd.pair (j.asBud.pair j.asTip)
  let go := args.plan.seq (stripMatrix z K)
  apply (test.plan.branch go p.snd.plan).cap
  intro x
  simp only [id_eq,peelTime,HI.bud,HI.tip,Atom.ticks]
  split <;> omega

def sweepTime (p : J) (l : List R) :=
  foldTime (fun j a => peel K ((p,j),a)) (fun j a => (thinStep z K).time ((p,j),a)) p.1.A l

def delete : Plan z K (fun p : J => p.1.delete p.2 z.reserve.indices)
    (fun p => 20+sweepTime z K p z.reserve.indices) := by
  let l := Plan.axis z K (J) .reserve
  let a := (Cell.left z K F (Finset R)).use .frozenA
  refine ⟨_,.fold l.run a.plan.run (thinStep z K).run,fun p =>
    Nat.add_le_add_right ?_ _⟩
  have i := l.le p
  have j := a.le p
  change a.time p ≤ 1+1+1 at j
  exact (Nat.add_le_add_right (Nat.add_le_add i j) _).trans (of_decide_eq_true rfl)

variable {z K} {f : Frozen T I R K} {M : Mat (Axes T I) K} {d : ℕ} {l : List R} {j : R}

theorem thin_bound (p : Prepared f M d z.time) (t : Tail z.time (j::l)) :
    (thinStep z K).time (((f,f.keep),j),f.delete f.keep l) ≤ 600000*N := by
  apply ((thinStep z K).le _).trans
  have pos : 0 < N := size.pos
  simp only [peelTime]
  split
  · rename_i hit
    have r := p.delete t.next
    have prior := (List.pairwise_cons.mp t.sorted).1
    have fresh : j ∉ l := fun h => lt_irrefl _ (prior j h)
    have active : j ∈ f.pending l := mem_filter.mpr ⟨hit.1,.inr fresh⟩
    have thin := r.thin j active hit.2
    have bound : (delDirty K (f.delete f.keep l,bud j,tip j)).card ≤ 4 := thin.rows r.same.alt
    have := Nat.mul_le_mul_left N bound
    omega
  omega

theorem sweep_bound (p : Prepared f M d z.time) (t : Tail z.time l) :
    sweepTime z K (f,f.keep) l ≤ 1+l.length*(600000*N+5) := by
  induction l with
  | nil => simp [sweepTime,foldTime]
  | cons j l ih =>
    have tail := ih t.next
    have next := thin_bound p t
    rw [List.length_cons,Nat.succ_mul]
    change sweepTime z K (f,f.keep) l +
      (thinStep z K).time (((f,f.keep),j),f.delete f.keep l) + 5 ≤ _
    omega

theorem sweep_all (p : Prepared f M d z.time) :
    sweepTime z K (f,f.keep) z.reserve.indices ≤ 610000*N^2 := by
  have t : Tail z.time z.reserve.indices := tail_axis z.reserve
  have len : z.reserve.indices.length < N := by
    change z.reserve.len < N
    rw [Axis.length_eq]
    exact size.reserve
  have h := sweep_bound p t
  have k := Nat.mul_le_mul_right (600000*N+5) len.le
  have n : N ≤ N*N := Nat.le_mul_of_pos_right _ size.pos
  have pos : 0 < N := size.pos
  rw [pow_two]
  rw [mul_add N, mul_left_comm N 600000] at k
  omega

end FastLDMI.HI.Code
