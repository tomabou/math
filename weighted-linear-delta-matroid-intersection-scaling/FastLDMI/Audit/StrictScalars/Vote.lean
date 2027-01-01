import FastLDMI.Audit.StrictScalars.Primitive
import FastLDMI.DNSClock.Run

/-! # Scalar implementation of both measured DNS comparison rules

Depth, parent and adjacency sizes are the stored fields used by DNSClock.
The field quotient under the vote and under the low comparison is the
guarded relay operation even on an inconsistent cache. -/

set_option linter.unusedSectionVars false
set_option maxRecDepth 2800

namespace FastLDMI.Audit.StrictScalars.Ballot
open LDMI Arms Arms.DNS CounterAudit CounterAudit.Sizes
open Arms.Dag (Measured)
open Gliding.Columns (divide divide_eq)
noncomputable section

variable {V K : Type} [Field K] [DecidableEq K] [DecidableEq V] {z : K → Bool}

inductive Step (V : Type) where
  | testList | branch | head | tail | call | split | output | ret
  | load | row (i : V) | entry (i : V) | stamp (i : V) | header (i : V)
  | countZero | subtract | fieldZero | either | addOrSub | saveCandidate | saveCount
  | readDepth | readParent | lt | scale | add | readData | readSize

def combine (z : K → Bool) (x : K) (p : K × ℕ) : K × ℕ :=
  let e := z (x - p.1)
  if decide (p.2 = 0) || e then (x,p.2+1) else (p.1,p.2-1)

theorem combine_eq (h : ZeroOracle z) (x : K) (p : K × ℕ) :
    combine z x p = combineVote x p := by
  have e : z (x - p.1) = decide (x = p.1) :=
    Bool.eq_iff_iff.mpr (((h _).trans sub_eq_zero).trans decide_eq_true_iff.symm)
  simp [combine,combineVote,e]

def voteGuard (z : K → Bool) (B : Matrix V V K) (i j : V) : List V → Measured (K × ℕ)
  | [] => ⟨(0,0),([.testList,.branch,.saveCandidate,.saveCount] : List (Step V)).length⟩
  | x :: l =>
    let r := voteGuard z B i j l
    let d := divide z (B i x) (B j x)
    let before : List (Step V) := [.testList,.branch,.head,.tail,.call,
      .load,.row i,.entry x,.load,.row j,.entry x]
    let after : List (Step V) := [.countZero,.subtract,.fieldZero,.either,.branch,
      .addOrSub,.saveCandidate,.saveCount]
    ⟨combine z d.value r.result,r.time+(before.length+d.cost+after.length)⟩

theorem vote_eq (h : ZeroOracle z) (B : Matrix V V K) (i j : V) (l : List V) :
    voteGuard z B i j l = vote B i j l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [voteGuard,vote,ih,divide_eq h,combine_eq h]
    rfl

def highGuard (z : K → Bool) (B : Matrix V V K) (a : V → Sized V) (n : ℕ)
    (i j : V) (s : Sizes.Tree V) : Service V :=
  let v := voteGuard z B i j (a j).data
  let r := DNSClock.collect B i j v.result.1 (n+1) s
  let code : List (Step V) := [.load,.load,.header j,.readData,.call,
    .load,.load,.load,.load,.add,.load,.call,
    .split,.readSize,.lt,.branch,.load,.load,.readData,.output,.output,.output,.output,.ret]
  ⟨(r.result.1,if n < r.result.2.size then none else some ⟨some j,r.result.2.data⟩),
    v.time+r.time+code.length⟩

def lowGuard (z : K → Bool) (B : Matrix V V K) (F : V → Stamp V)
    (a : V → Sized V) (n : ℕ) (i j : V) (s : Sizes.Tree V) : Service V :=
  if (F j).depth < (F i).depth then
    ⟨(s,some ⟨some j,(a i).data⟩),discardFee⟩
  else if (F i).depth < (F j).depth then
    ⟨(s,some ⟨some i,(a j).data⟩),discardFee⟩
  else
    let p := (F j).parent
    let d := divide z (B i p) (B j p)
    let y := DNSClock.collect B i j d.value (6*n+1) s
    let before : List (Step V) := [.stamp i,.stamp j,.readDepth,.readDepth,.lt,.branch,.lt,.branch,
      .readParent,.row i,.entry p,.row j,.entry p]
    let after : List (Step V) := [.load,.scale,.add,.load,.call,.split,.readData,
      .output,.output,.output,.output,.output,.ret]
    ⟨(y.result.1,some ⟨some j,y.result.2.data⟩),y.time+(before.length+d.cost+after.length)⟩

theorem high_eq (h : ZeroOracle z) (B : Matrix V V K) (a : V → Sized V) (n : ℕ)
    (i j : V) (s : Sizes.Tree V) :
    highGuard z B a n i j s = DNSClock.highCompare B a n i j s := by
  simp only [highGuard,DNSClock.highCompare,vote_eq h]
  rfl

theorem low_eq (h : ZeroOracle z) (B : Matrix V V K) (F : V → Stamp V)
    (a : V → Sized V) (n : ℕ) (i j : V) (s : Sizes.Tree V) :
    lowGuard z B F a n i j s = DNSClock.lowCompare B F a n i j s := by
  simp only [lowGuard,DNSClock.lowCompare,divide_eq h,ratio]
  rfl

def rules (z : K → Bool) : DNSClock.Mode V K → Rules V
  | .high B m a n => ⟨Sizes.highSeed n m a,highGuard z B a n⟩
  | .low B r F m a n => ⟨Sizes.lowSeed B r F m a,lowGuard z B F a n⟩

theorem rules_eq (h : ZeroOracle z) (D : DNSClock.Mode V K) :
    rules z D = DNSClock.rules D := by
  cases D with
  | high B m a n =>
    have e : highGuard z B a n = DNSClock.highCompare B a n :=
      funext fun i => funext fun j => funext fun s => high_eq h B a n i j s
    rw [rules,e]
    rfl
  | low B r F m a n =>
    have e : lowGuard z B F a n = DNSClock.lowCompare B F a n :=
      funext fun i => funext fun j => funext fun s => low_eq h B F a n i j s
    rw [rules,e]
    rfl

theorem run_eq (h : ZeroOracle z) (D : DNSClock.Mode V K) (m k : ℕ) (a : Sizes.State V) :
    Sizes.run (rules z D) m k a = DNSClock.run D m k a := by
  rw [rules_eq h,DNSClock.run_eq]

end
end FastLDMI.Audit.StrictScalars.Ballot
