import FastLDMI.Motion.Code.Input

/-!
# Reading the decision and all admissible pivot starts

One partition suffices. A one-hot vector can be built separately for
each start while retaining a quadratic bound.
-/
open Matrix Sum Finset LDMI
open scoped Matrix Classical
namespace FastLDMI.Motion.Code
open Polar Star Scan Micro Micro.Code
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]

def decision (d : Axis V) (x : Block V K) :=
  plan x.1 (tight x.2.2.2 x.2.1) x.2.2.1 (Scan.output (d.sum d) (prepare x))

def starts (s : State (H V) K) : Finset V :=
  univ.filter fun i => s.detects (unitVec K (inr i))

def choices (d : Axis V) (x : Block V K) :=
  starts (Scan.output (d.sum d) (prepare x))

def contract (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K (256*(d.len+1)) (fun x : Block V K × Wide V K =>
      Motion.lower x.1.2.2.1 x.2.1 x.2.2) := by
  let A := Block V K × Wide V K
  let t := (input K (A × V)).first.first.last.last.first
  let p := (input K (A × V)).first.last.first
  let u := (input K (A × V)).first.last.last
  let i := right K A V
  let g := (p.tag (d.sum d) (i.inl V)).cases (right K _ V) (right K _ V)
  let m := (t.mem d i).branch (.atom (.kind .pin)) (p.stateKind (d.sum d) (i.inl V))
  let v := u.atIdx (d.sum d) (i.inl V)
  let y := ((tab d g).pair ((tab d m).pair (tab d v))).use .makePlan
  refine (y.cap ?_).asFunction ?_
  · simp only [Atom.time]; omega
  intro x
  have b : (fun i => if decide (i ∈ x.1.2.2.1) then Kind.pin else x.2.1.mode (inl i)) =
      (fun i => if i ∈ x.1.2.2.1 then Kind.pin else x.2.1.mode (inl i)) := by simp
  exact congrArg (fun m => Decision.mk (fun i => erase (x.2.1.tag (inl i))) m
    (fun i => x.2.2 (inl i))) b

def vectors (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K (64*(d.len+1)) (fun x : Wide V K × V => unitVec K (inr (α := V) x.2)) := by
  let k := ((right K (Wide V K) V).fst (H V)).inr V
  let i := right K (Wide V K × V) (H V)
  let p := tab (d.sum d) ((k.index (d.sum d) i).branch (one K _) (zero K _))
  refine (p.cap ?_).asFunction ?_
  · simp only [Atom.time,sum_len]; omega
  intro x; funext j
  change (if decide (inr x.2 = j) then (1:K) else 0) = _
  simp [delta]

def allStarts (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K (1024*(d.len+1)^2) (fun x : Wide V K => starts x.1) := by
  let s := (left K (Wide V K) V).first
  let p := (s.pair (vectors d K)).seq (.scan (Scan.Machine.Code.check (d.sum d) K))
  let y := mask d p
  refine (y.cap ?_).asFunction ?_
  · simp only [Atom.time,sum_len]; nlinarith
  intro x
  ext i
  change i ∈ univ.filter (fun j => decide (x.1.detects (unitVec K (inr j))) = true) ↔ _
  simp [starts]

def inspect (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K (180000*(d.len+1)^2) (fun x : Block V K => (choices d x,decision d x)) := by
  let p := (build d K).seq (.scan (Scan.Machine.Code.partition (d.sum d) K))
  let a := (allStarts d K).snd (Block V K)
  let y := p.bind (a.pair (contract d K))
  exact y.cap (by simp only [sum_len]; nlinarith)

theorem mem_choices (d : Axis V) {x : Block V K}
    (b : Base x.1 (tight x.2.2.2 x.2.1) x.2.2.1) (i : V) :
    i ∈ choices d x ↔ Pivotable x.1 (tight x.2.2.2 x.2.1) x.2.2.1 i := by
  simp only [choices,starts,mem_filter,mem_univ,true_and]
  exact detects_iff b (Scan.complete b.proper.facts (d.sum d))

end
end FastLDMI.Motion.Code
