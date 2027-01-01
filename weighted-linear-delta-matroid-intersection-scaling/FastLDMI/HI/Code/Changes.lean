import FastLDMI.HI.Code.Issue

/-!
# Writing the new labels and support masks

Support masks are references. Each new high label is charged for
an explicit scan of the real pairs for each exclusive-or. A second
linear scan can replace a single reference, with no duplication of
the referenced rows.
-/
set_option maxHeartbeats 600000
namespace FastLDMI.HI.Code
open LDMI Finset Sum
open scoped symmDiff

variable {T I R U : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R]
    (z : Schedule T I R) (K : Type) [Field K] [DecidableEq K]

local notation "W" => V T I R
local notation "D" => Board T I R K
local notation "N" => size T I R
local notation "P" => D × W × W × Finset W

def overwrite (e : Element T I R U) : Plan z K
    (fun p : (W → U) × W × U => fun i => if i = p.2.1 then p.2.2 else p.1 i)
    (fun _ => 100*N) := by
  let p := Cell.left z K ((W → U) × W × U) W
  let i := Cell.right z K ((W → U) × W × U) W
  let f := (i.eqV p.snd.fst).branch p.snd.snd (p.fst.get i e)
  apply (Plan.tab .vertex f).cap
  intro x
  simp only [Lane.axis,axis_len,Atom.ticks,size]
  omega

def announce : Plan z K
    (fun p : D × ℕ × Finset W => p.1.announce p.2.1 p.2.2)
    (fun _ => 100*N) := by
  let p := Cell.left z K (D × ℕ × Finset W) W
  let i := Cell.right z K (D × ℕ × Finset W) W
  let b := p.fst
  let val := p.snd.fst.binary (b.level (b.parent i)) .sub
  let f := (p.snd.snd.hasV i).branch val (b.level i)
  apply (Plan.tab .vertex f).cap
  intro x
  simp only [Lane.axis,axis_len,Atom.ticks,size]
  omega

def three : Plan z K
    (fun p : ((P) × W) => p.1.1.mask p.1.2.1 ∆ p.1.1.mask p.1.2.2.1 ∆
      p.1.1.mask (p.1.1.parent p.2))
    (fun _ => 300*N) := by
  let p := Cell.left z K (P) W
  let i := Cell.right z K (P) W
  let b := p.fst
  let first := (b.mask p.snd.fst).plan
  let second := (b.mask p.snd.snd.fst).plan
  let third := (b.mask (b.parent i)).plan
  apply ((first.xor second .real).xor third .real).cap
  intro x
  have pos : 0 < N := size.pos
  simp only [Atom.ticks]; omega

def combineOne : Plan z K
    (fun p : ((P) × W) => p.1.1.combine p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
    (fun p => 100 + if p.2 ∈ p.1.2.2.2 then 300*N else 0) := by
  let p := Cell.left z K (P) W
  let i := Cell.right z K (P) W
  let b := p.fst
  let h := p.snd.snd.snd.hasV i
  let hit := (h.cap (m := 40) (of_decide_eq_true rfl)).plan
  let no := ((b.mask i).cap (m := 40) (of_decide_eq_true rfl)).plan
  apply (hit.branch (three z K) no).fit
  · intro x; rfl
  intro x
  change 40 + 1 + (if x.2 ∈ x.1.2.2.2 then 300*N else 40) ≤ _
  split <;> omega

def combine : Plan z K
    (fun p : P => p.1.combine p.2.1 p.2.2.1 p.2.2.2)
    (fun p => 400*(N + N*p.2.2.2.card)) := by
  apply (Plan.vector .vertex (combineOne z K)).cap
  intro x
  apply (visit_two (n := 100) (m := 300*N) (t := fun i => 100 + if i ∈ x.2.2.2 then 300*N else 0)
    z.axis x.2.2.2 (fun _ => le_rfl)).trans
  have le : Fintype.card W < N := size.support
  rw [mul_comm _ (300*N),mul_assoc 300,mul_add 400]
  omega

def Released (x : Update T I R K) :=
  let l := x.2.2.2.1
  let a := x.2.2.2.2
  Layout x.1.1 (issue K x) x.1.2 l.2.1 l.2.2 a.2.1.1 a.2.1.2 a.2.2

variable {K}

omit [DecidableEq K] in
theorem release_bound {x : Update T I R K} (h : Released K x) (bound : x.1.2 < N) :
    placeTime z (shuffle K x) ≤ 25000*N  := by
  have eq : shuffle K x =
      (x.1.1.rank,(issue K x).level,x.1.2,(issue K x).assigned,
        x.2.2.2.1.2.1,x.2.2.2.1.2.2,x.2.2.2.2.2.1.1,x.2.2.2.2.2.1.2,x.2.2.2.2.2.2) := rfl
  rw [eq]
  exact placeTime_bound z (B := x.1.1) (C := issue K x) h bound

end FastLDMI.HI.Code
