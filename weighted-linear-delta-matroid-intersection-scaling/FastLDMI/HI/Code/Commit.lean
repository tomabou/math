import FastLDMI.HI.Code.Changes
import FastLDMI.HI.Code.Log

/-! # Completing a mutation and publishing the record -/
namespace FastLDMI.HI.Code
open LDMI Finset Sum
variable {T I R : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] (z : Schedule T I R)
    (K : Type) [Field K] [DecidableEq K]

local notation "W" => V T I R
local notation "N" => size T I R
local notation "S" => Session T I R K
local notation "U" => Update T I R K
local notation "P" => S × W × U

def commitTime (s : S) (x : U) :=
  5000*(N+s.log.length) + placeTime z (shuffle K x)

def commit : Plan z K
    (fun p : P => p.1.publish (issue K p.2.2) p.2.1 p.2.2.2.2.2.2.1.1 p.2.2.2.2.2.1.1.1)
    (fun p => commitTime z K p.1 p.2.2) := by
  let a := Cell.input z K (P)
  let s := a.fst
  let u := a.snd.fst
  let x := a.snd.snd
  let b := x.plan.seq (issuePlan z K)
  let t := x.snd.snd.snd
  let e := t.snd.fst.fst
  let h := t.fst.fst.fst
  let args := s.plan.pair (b.pair (u.pair (e.pair h)).plan)
  apply (args.seq (publish z K)).fit
  · intro p; rfl
  intro x
  have pos : 0 < N := size.pos
  simp only [commitTime,Atom.ticks,id_eq]
  omega

variable {z K} {M : Mat (Axes T I) K} {s : Session T I R K}

omit [DecidableEq K] in
theorem log_length (ok : Good z M s) : s.log.length ≤ 2*N :=
  ok.length.trans (Nat.mul_le_mul_left _ size.real.le)

omit [DecidableEq K] in
theorem commit_bound {x : Update T I R K} (h : Released K x) (bound : x.1.2 < N)
    (ok : Good z M s) : commitTime z K s x ≤ 40000*N := by
  have r := release_bound z h bound
  have l := log_length ok
  rw [commitTime]
  omega

end FastLDMI.HI.Code
